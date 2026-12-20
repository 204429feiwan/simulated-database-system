#include <QApplication>
#include <QMainWindow>
#include <QStandardItemModel>
#include <QStandardItem>
#include <QTableView>
#include <QComboBox>
#include <QPushButton>
#include <QVBoxLayout>
#include <QHBoxLayout>
#include <QHeaderView>
#include <QMessageBox>
#include <QFile>
#include <QSaveFile>
#include <QLabel>
#include <QGraphicsDropShadowEffect>
#include <QRegularExpression>
#include <QFont>
#include <QFrame>
#include <QTimer>
#include <QListWidget>
#include <QListWidgetItem>
#include <QClipboard>
#include <QSettings>
#include <QMap>
#include <QSet>
#include <QDir>
#include <QPalette>
#include <QCoreApplication>
#include <QAbstractItemView>
#include <QColor>
#include <QLineEdit>
#include <QPlainTextEdit>
#include <QSyntaxHighlighter>
#include <QTextCharFormat>
#include <QTextCursor>
#include <QScrollBar>
#include <QIntValidator>
#include <QFileDialog>
#include <QDateTime>
#include <cmath>
#include <algorithm>

struct SqlSampleItem
{
    QString desc;
    QString sql;
};

struct TableData
{
    QStringList headers;
    QList<QStringList> rows;
};

static bool isValidUtf8(const QByteArray &data)
{
    const auto *bytes = reinterpret_cast<const unsigned char *>(data.constData());
    const int n = data.size();

    for (int i = 0; i < n;)
    {
        unsigned char c = bytes[i];

        if (c <= 0x7F)
        {
            ++i;
            continue;
        }

        int extra = 0;

        if ((c & 0xE0) == 0xC0)
        {
            extra = 1;
            if (c < 0xC2)
                return false;
        }
        else if ((c & 0xF0) == 0xE0)
        {
            extra = 2;
        }
        else if ((c & 0xF8) == 0xF0)
        {
            extra = 3;
            if (c > 0xF4)
                return false;
        }
        else
        {
            return false;
        }

        if (i + extra >= n)
            return false;

        for (int j = 1; j <= extra; ++j)
        {
            if ((bytes[i + j] & 0xC0) != 0x80)
                return false;
        }

        if (extra == 2)
        {
            unsigned char b1 = bytes[i];
            unsigned char b2 = bytes[i + 1];
            if (b1 == 0xE0 && b2 < 0xA0)
                return false;
            if (b1 == 0xED && b2 >= 0xA0)
                return false;
        }

        if (extra == 3)
        {
            unsigned char b1 = bytes[i];
            unsigned char b2 = bytes[i + 1];
            if (b1 == 0xF0 && b2 < 0x90)
                return false;
            if (b1 == 0xF4 && b2 > 0x8F)
                return false;
        }

        i += extra + 1;
    }

    return true;
}

static QString decodeBytes(const QByteArray &data)
{
    if (data.startsWith("\xEF\xBB\xBF"))
    {
        return QString::fromUtf8(data.mid(3));
    }

    if (isValidUtf8(data))
    {
        return QString::fromUtf8(data);
    }

    return QString::fromLocal8Bit(data);
}

static QString trimTrailingSemicolons(QString s)
{
    s = s.trimmed();
    while (s.endsWith(';'))
    {
        s.chop(1);
        s = s.trimmed();
    }
    return s;
}

static QString normalizeSpaces(const QString &s)
{
    QString out;
    out.reserve(s.size());
    bool inSingle = false;
    bool inDouble = false;
    bool lastWasSpace = false;

    for (int i = 0; i < s.size(); ++i)
    {
        const QChar ch = s[i];

        if (ch == '\'' && !inDouble)
        {
            if (inSingle && i + 1 < s.size() && s[i + 1] == '\'')
            {
                out += ch;
                out += ch;
                ++i;
                continue;
            }
            inSingle = !inSingle;
            out += ch;
            lastWasSpace = false;
            continue;
        }

        if (ch == '"' && !inSingle)
        {
            if (inDouble && i + 1 < s.size() && s[i + 1] == '"')
            {
                out += ch;
                out += ch;
                ++i;
                continue;
            }
            inDouble = !inDouble;
            out += ch;
            lastWasSpace = false;
            continue;
        }

        if (!inSingle && !inDouble && ch.isSpace())
        {
            if (!lastWasSpace)
            {
                out += ' ';
                lastWasSpace = true;
            }
            continue;
        }

        out += ch;
        lastWasSpace = false;
    }

    return out.trimmed();
}

static bool isSqlIdentChar(QChar c)
{
    return c.isLetterOrNumber() || c == '_';
}

static bool isSqlWordBoundary(const QString &s, int pos, int len)
{
    if (pos > 0 && isSqlIdentChar(s[pos - 1]))
        return false;
    if (pos + len < s.size() && isSqlIdentChar(s[pos + len]))
        return false;
    return true;
}

static int findSqlKeywordOutsideQuotes(const QString &s, int start, const QString &keyword)
{
    bool inSingle = false;
    bool inDouble = false;

    for (int i = start; i <= s.size() - keyword.size(); ++i)
    {
        const QChar ch = s[i];

        if (ch == '\'' && !inDouble)
        {
            if (inSingle && i + 1 < s.size() && s[i + 1] == '\'')
            {
                ++i;
                continue;
            }
            inSingle = !inSingle;
            continue;
        }

        if (ch == '"' && !inSingle)
        {
            if (inDouble && i + 1 < s.size() && s[i + 1] == '"')
            {
                ++i;
                continue;
            }
            inDouble = !inDouble;
            continue;
        }

        if (inSingle || inDouble)
            continue;

        if (s.mid(i, keyword.size()).compare(keyword, Qt::CaseInsensitive) == 0 &&
            isSqlWordBoundary(s, i, keyword.size()))
        {
            return i;
        }
    }

    return -1;
}

static QString addSpacesAroundSqlOperators(const QString &sql)
{
    QString out;
    out.reserve(sql.size() + 32);
    bool inSingle = false;
    bool inDouble = false;

    auto appendSpace = [&out]() {
        if (!out.isEmpty() && out.back() != ' ')
            out += ' ';
    };

    for (int i = 0; i < sql.size(); ++i)
    {
        const QChar ch = sql[i];

        if (ch == '\'' && !inDouble)
        {
            if (inSingle && i + 1 < sql.size() && sql[i + 1] == '\'')
            {
                out += ch;
                out += ch;
                ++i;
                continue;
            }
            inSingle = !inSingle;
            out += ch;
            continue;
        }

        if (ch == '"' && !inSingle)
        {
            if (inDouble && i + 1 < sql.size() && sql[i + 1] == '"')
            {
                out += ch;
                out += ch;
                ++i;
                continue;
            }
            inDouble = !inDouble;
            out += ch;
            continue;
        }

        if (!inSingle && !inDouble)
        {
            if (i + 1 < sql.size())
            {
                const QString two = sql.mid(i, 2);
                if (two == ">=" || two == "<=" || two == "<>" || two == "!=")
                {
                    appendSpace();
                    out += two;
                    out += ' ';
                    ++i;
                    continue;
                }
            }

            if (ch == '=' || ch == '>' || ch == '<')
            {
                appendSpace();
                out += ch;
                if (i + 1 < sql.size() && !sql[i + 1].isSpace())
                    out += ' ';
                continue;
            }

            if (ch == ',')
            {
                out += ch;
                out += ' ';
                continue;
            }
        }

        if (ch.isSpace())
        {
            if (!out.isEmpty() && out.back() != ' ')
                out += ' ';
            continue;
        }

        out += ch;
    }

    return out.trimmed();
}

static QString formatSqlForDisplay(const QString &input)
{
    QString sql = addSpacesAroundSqlOperators(normalizeSpaces(trimTrailingSemicolons(input)));
    if (sql.isEmpty())
        return sql;

    struct BreakRule
    {
        const char *keyword;
        bool indent;
    };

    static const BreakRule rules[] = {
        {"ORDER BY", false},
        {"INSERT INTO", false},
        {"SELECT", false},
        {"UPDATE", false},
        {"DELETE", false},
        {"FROM", false},
        {"WHERE", false},
        {"SET", false},
        {"VALUES", false},
        {"AND", true},
        {"OR", true},
    };

    struct BreakPoint
    {
        int pos;
        QString prefix;
    };

    QList<BreakPoint> breaks;

    for (const BreakRule &rule : rules)
    {
        const QString keyword = QString::fromLatin1(rule.keyword);
        int search = 0;

        while (true)
        {
            const int pos = findSqlKeywordOutsideQuotes(sql, search, keyword);
            if (pos < 0)
                break;

            if (pos > 0)
            {
                breaks.append({pos, rule.indent ? QStringLiteral("\n  ") : QStringLiteral("\n")});
            }

            search = pos + keyword.size();
        }
    }

    std::sort(breaks.begin(), breaks.end(), [](const BreakPoint &a, const BreakPoint &b) {
        return a.pos > b.pos;
    });

    QSet<int> usedPos;
    for (const BreakPoint &point : breaks)
    {
        if (usedPos.contains(point.pos))
            continue;

        usedPos.insert(point.pos);
        sql.insert(point.pos, point.prefix);
    }

    return sql.trimmed();
}

static bool isIdentifier(const QString &s)
{
    static const QRegularExpression re(R"(^[A-Za-z_][A-Za-z0-9_]*$)");
    return re.match(s.trimmed()).hasMatch();
}

static bool isQualifiedField(const QString &s, QString &table, QString &field)
{
    static const QRegularExpression re(R"(^([A-Za-z_][A-Za-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_]*)$)");
    const auto m = re.match(s.trimmed());
    if (!m.hasMatch())
        return false;
    table = m.captured(1).trimmed().toLower();
    field = m.captured(2).trimmed();
    return true;
}

static QString canonicalFieldName(const QString &field)
{
    const QString f = field.trimmed().toLower();
    if (f == "class_id" || f == "clazz_id")
        return "clazz_id";
    if (f == "score" || f == "result")
        return "result";
    return f;
}

static int headerIndex(const QStringList &headers, const QString &field)
{
    const QString target = canonicalFieldName(field);
    for (int i = 0; i < headers.size(); ++i)
    {
        if (canonicalFieldName(headers[i]) == target)
            return i;
    }
    return -1;
}

static QString displayHeaderFor(const QString &header)
{
    static const QMap<QString, QString> map = {
        {"ID", "ID"},
        {"NAME", "姓名"},
        {"SEX", "性别"},
        {"CLASS_ID", "班级ID"},
        {"CLAZZ_ID", "班级ID"},
        {"COURSE_ID", "课程ID"},
        {"STU_ID", "学生ID"},
        {"SCORE", "分数"},
        {"RESULT", "分数"},
        {"CLASS_NAME", "班级名称"},
        {"COURSE_NAME", "课程名称"}};

    return map.value(header.trimmed().toUpper(), header.trimmed());
}

static QString csvEscape(const QString &value)
{
    QString s = value;
    s.replace("\"", "\"\"");

    const bool needQuotes = s.contains(',') || s.contains('"') || s.contains('\n') ||
                            s.contains('\r') || s.startsWith(' ') || s.endsWith(' ');

    if (needQuotes)
        return "\"" + s + "\"";

    return s;
}

static QStringList splitCsvLine(const QString &line, QString &err)
{
    QStringList parts;
    QString current;
    bool inQuote = false;

    for (int i = 0; i < line.size(); ++i)
    {
        const QChar ch = line[i];

        if (ch == '"')
        {
            if (inQuote && i + 1 < line.size() && line[i + 1] == '"')
            {
                current += '"';
                ++i;
            }
            else
            {
                inQuote = !inQuote;
            }
            continue;
        }

        if (ch == ',' && !inQuote)
        {
            parts << current;
            current.clear();
            continue;
        }

        current += ch;
    }

    if (inQuote)
    {
        err = "CSV 双引号未闭合";
        return {};
    }

    parts << current;
    return parts;
}

static bool validateTableRows(const QString &tableName, const QStringList &headers,
                              const QList<QStringList> &rows, QString &err)
{
    const QString table = tableName.trimmed().toLower();
    const QStringList keyFields = table == "tab_score" ? QStringList{"stu_id", "course_id"} : QStringList{"id"};
    QList<int> keyIndexes;
    for (const QString &field : keyFields)
    {
        const int index = headerIndex(headers, field);
        if (index < 0) { err = "CSV 缺少主键字段：" + field; return false; }
        keyIndexes << index;
    }
    QSet<QString> keys;
    for (int rowIndex = 0; rowIndex < rows.size(); ++rowIndex)
    {
        const QStringList &row = rows[rowIndex];
        if (row.size() != headers.size())
        {
            err = QString("第 %1 条记录列数错误：应为 %2 列，实际为 %3 列").arg(rowIndex + 1).arg(headers.size()).arg(row.size());
            return false;
        }
        for (int column = 0; column < headers.size(); ++column)
        {
            const QString field = canonicalFieldName(headers[column]);
            const QString value = row[column].trimmed();
            if (value.isEmpty())
            {
                err = QString("第 %1 条记录的 %2 不能为空").arg(rowIndex + 1).arg(headers[column]);
                return false;
            }
            if (field == "id" || field == "stu_id" || field == "course_id" || field == "clazz_id")
            {
                static const QRegularExpression digits(R"(^\d+$)");
                if (!digits.match(value).hasMatch())
                {
                    err = QString("第 %1 条记录的 %2 必须是数字").arg(rowIndex + 1).arg(headers[column]);
                    return false;
                }
            }
            else if (field == "result")
            {
                bool ok = false;
                const int score = value.toInt(&ok);
                if (!ok || score < 0 || score > 100)
                {
                    err = QString("第 %1 条记录的成绩必须是 0 到 100 之间的整数").arg(rowIndex + 1);
                    return false;
                }
            }
        }
        QStringList keyParts;
        for (const int index : keyIndexes) keyParts << row[index].trimmed();
        const QString key = keyParts.join(QChar(0x1f));
        if (keys.contains(key))
        {
            err = QString("主键重复：%1").arg(keyParts.join(", "));
            return false;
        }
        keys.insert(key);
    }
    return true;
}

static bool isQuoteChar(QChar ch)
{
    return ch == '\'' || ch == '"';
}

static QStringList splitSqlListByComma(const QString &text, QString &err)
{
    QStringList parts;
    QString current;
    bool inSingle = false;
    bool inDouble = false;

    for (int i = 0; i < text.size(); ++i)
    {
        const QChar ch = text[i];

        if (ch == '\'' && !inDouble)
        {
            current += ch;
            if (inSingle && i + 1 < text.size() && text[i + 1] == '\'')
            {
                current += '\'';
                ++i;
                continue;
            }
            inSingle = !inSingle;
            continue;
        }

        if (ch == '"' && !inSingle)
        {
            current += ch;
            if (inDouble && i + 1 < text.size() && text[i + 1] == '"')
            {
                current += ch;
                ++i;
                continue;
            }
            inDouble = !inDouble;
            continue;
        }

        if (ch == ',' && !inSingle && !inDouble)
        {
            parts << current.trimmed();
            current.clear();
            continue;
        }

        current += ch;
    }

    if (inSingle)
    {
        err = "单引号未闭合";
        return {};
    }
    if (inDouble)
    {
        err = "双引号未闭合";
        return {};
    }

    parts << current.trimmed();

    for (const QString &p : parts)
    {
        if (p.trimmed().isEmpty())
        {
            err = "列表中存在空值或多余的逗号";
            return {};
        }
    }

    return parts;
}

static int findUnquotedChar(const QString &text, QChar target)
{
    bool inSingle = false;
    bool inDouble = false;

    for (int i = 0; i < text.size(); ++i)
    {
        const QChar ch = text[i];

        if (ch == '\'' && !inDouble)
        {
            if (inSingle && i + 1 < text.size() && text[i + 1] == '\'')
            {
                ++i;
                continue;
            }
            inSingle = !inSingle;
            continue;
        }

        if (ch == '"' && !inSingle)
        {
            if (inDouble && i + 1 < text.size() && text[i + 1] == '"')
            {
                ++i;
                continue;
            }
            inDouble = !inDouble;
            continue;
        }

        if (!inSingle && !inDouble && ch == target)
            return i;
    }

    return -1;
}

static QString parseSqlValueToken(const QString &token, QString &err)
{
    QString t = token.trimmed();

    if (t.isEmpty())
    {
        err = "值不能为空";
        return {};
    }

    const QChar quote = t.front();
    const bool quoted = isQuoteChar(quote);

    if (quoted)
    {
        if (!t.endsWith(quote) || t.size() < 2)
        {
            err = "字符串引号不匹配：" + token;
            return {};
        }

        QString inner = t.mid(1, t.size() - 2);
        if (quote == '\'')
            inner.replace("''", "'");
        else
            inner.replace("\"\"", "\"");

        return inner;
    }

    if (t.contains(QRegularExpression(R"(\s)")))
    {
        err = "值包含空格时必须使用引号包裹：" + token;
        return {};
    }

    static const QRegularExpression chineseRe(R"([\x{4e00}-\x{9fff}])");
    if (chineseRe.match(t).hasMatch())
    {
        err = "中文字符串必须使用引号包裹：" + token;
        return {};
    }

    return t;
}

static QStringList splitByKeywordOutsideQuotes(const QString &text, const QString &keyword, QString &err)
{
    QStringList parts;
    QString current;
    bool inSingle = false;
    bool inDouble = false;

    const int n = text.size();
    const int kwLen = keyword.size();

    for (int i = 0; i < n;)
    {
        const QChar ch = text[i];

        if (ch == '\'' && !inDouble)
        {
            current += ch;
            if (inSingle && i + 1 < n && text[i + 1] == '\'')
            {
                current += '\'';
                i += 2;
                continue;
            }
            inSingle = !inSingle;
            ++i;
            continue;
        }

        if (ch == '"' && !inSingle)
        {
            current += ch;
            if (inDouble && i + 1 < n && text[i + 1] == '"')
            {
                current += ch;
                i += 2;
                continue;
            }
            inDouble = !inDouble;
            ++i;
            continue;
        }

        if (!inSingle && !inDouble && i + kwLen <= n &&
            QString::compare(text.mid(i, kwLen), keyword, Qt::CaseInsensitive) == 0)
        {
            const QChar before = (i > 0) ? text[i - 1] : QChar();
            const QChar after = (i + kwLen < n) ? text[i + kwLen] : QChar();

            const bool leftBoundary = (i == 0) || !(before.isLetterOrNumber() || before == '_');
            const bool rightBoundary = (i + kwLen == n) || !(after.isLetterOrNumber() || after == '_');

            if (leftBoundary && rightBoundary)
            {
                parts << current.trimmed();
                current.clear();
                i += kwLen;
                continue;
            }
        }

        current += ch;
        ++i;
    }

    if (inSingle)
    {
        err = "单引号未闭合";
        return {};
    }
    if (inDouble)
    {
        err = "双引号未闭合";
        return {};
    }

    parts << current.trimmed();

    for (const QString &p : parts)
    {
        if (p.isEmpty())
        {
            err = keyword + " 逻辑连接符位置错误";
            return {};
        }
    }

    return parts;
}

static bool compareValues(const QString &left, const QString &right, const QString &op)
{
    bool ok1 = false;
    bool ok2 = false;

    const double d1 = left.toDouble(&ok1);
    const double d2 = right.toDouble(&ok2);

    if (ok1 && ok2)
    {
        if (op == "=")
            return std::abs(d1 - d2) < 1e-12;
        if (op == "!=" || op == "<>")
            return std::abs(d1 - d2) >= 1e-12;
        if (op == "<")
            return d1 < d2;
        if (op == "<=")
            return d1 <= d2;
        if (op == ">")
            return d1 > d2;
        if (op == ">=")
            return d1 >= d2;
    }

    const int cmp = QString::compare(left, right, Qt::CaseInsensitive);

    if (op == "=")
        return cmp == 0;
    if (op == "!=" || op == "<>")
        return cmp != 0;
    if (op == "<")
        return cmp < 0;
    if (op == "<=")
        return cmp <= 0;
    if (op == ">")
        return cmp > 0;
    if (op == ">=")
        return cmp >= 0;

    return false;
}

struct FieldRef
{
    QString table;
    QString field;
    bool qualified = false;
};

static bool parseFieldRefToken(const QString &token, FieldRef &ref, QString &err)
{
    const QString t = token.trimmed();
    if (t.isEmpty())
    {
        err = "字段不能为空";
        return false;
    }

    QString tableName;
    QString fieldName;
    if (isQualifiedField(t, tableName, fieldName))
    {
        ref.table = tableName;
        ref.field = fieldName;
        ref.qualified = true;
        return true;
    }

    if (!isIdentifier(t))
    {
        err = "字段语法错误：" + t;
        return false;
    }

    ref.table.clear();
    ref.field = t;
    ref.qualified = false;
    return true;
}

struct RowContext
{
    QStringList tables;
    QMap<QString, TableData> tableData;
    QMap<QString, int> rowIndex;
};

struct ParsedSelect
{
    QStringList selectFields;
    QStringList fromTables;
    QString whereClause;
    QString orderField;
    QString orderTable;
    QString orderDir = "ASC";
    bool multiTable = false;
};

static bool resolveFieldValue(const FieldRef &ref, const RowContext &ctx, QString &value, QString &err)
{
    if (ref.qualified)
    {
        if (!ctx.tableData.contains(ref.table))
        {
            err = "表不存在：" + ref.table;
            return false;
        }

        const TableData &td = ctx.tableData.value(ref.table);
        const int idx = headerIndex(td.headers, ref.field);
        if (idx < 0)
        {
            err = "字段不存在：" + ref.table + "." + ref.field;
            return false;
        }

        const int rowIdx = ctx.rowIndex.value(ref.table, -1);
        if (rowIdx < 0 || rowIdx >= td.rows.size())
        {
            err = "行索引无效";
            return false;
        }

        const QStringList &row = td.rows[rowIdx];
        value = (idx < row.size()) ? row[idx].trimmed() : QString();
        return true;
    }

    if (ctx.tables.size() == 1)
    {
        const QString table = ctx.tables.first();
        const TableData &td = ctx.tableData.value(table);
        const int idx = headerIndex(td.headers, ref.field);
        if (idx < 0)
        {
            err = "字段不存在：" + ref.field;
            return false;
        }

        const int rowIdx = ctx.rowIndex.value(table, -1);
        if (rowIdx < 0 || rowIdx >= td.rows.size())
        {
            err = "行索引无效";
            return false;
        }

        const QStringList &row = td.rows[rowIdx];
        value = (idx < row.size()) ? row[idx].trimmed() : QString();
        return true;
    }

    err = "多表查询中字段必须写成 表名.字段名 的形式：" + ref.field;
    return false;
}

static int findOrderColumnIndex(
    const QStringList &selectFields,
    const QString &orderField,
    const QString &orderTable,
    QString &err)
{
    if (orderField.isEmpty())
        return -1;

    for (int i = 0; i < selectFields.size(); ++i)
    {
        FieldRef ref;
        if (!parseFieldRefToken(selectFields.at(i), ref, err))
            return -1;

        if (!ref.qualified)
            continue;

        if (!orderTable.isEmpty())
        {
            if (ref.table == orderTable &&
                QString::compare(ref.field, orderField, Qt::CaseInsensitive) == 0)
            {
                return i;
            }
        }
        else if (QString::compare(ref.field, orderField, Qt::CaseInsensitive) == 0)
        {
            return i;
        }
    }

    return -1;
}

struct WhereAtom
{
    FieldRef left;
    QString op;
    bool rightIsField = false;
    FieldRef rightField;
    QString literalValue;
};

static bool parseWhereAtom(const QString &condition, WhereAtom &atom, QString &err)
{
    static const QRegularExpression re(
        R"(^\s*((?:[A-Za-z_][A-Za-z0-9_]*\.)?[A-Za-z_][A-Za-z0-9_]*)\s*(=|!=|<>|<=|>=|<|>|LIKE)\s*(.+?)\s*$)",
        QRegularExpression::CaseInsensitiveOption);

    const auto m = re.match(condition);
    if (!m.hasMatch())
    {
        err = "WHERE 条件语法错误：" + condition;
        return false;
    }

    if (!parseFieldRefToken(m.captured(1), atom.left, err))
        return false;

    atom.op = m.captured(2).trimmed().toUpper();
    const QString rhs = m.captured(3).trimmed();

    QString tableName;
    QString fieldName;
    if (isQualifiedField(rhs, tableName, fieldName))
    {
        atom.rightIsField = true;
        return parseFieldRefToken(rhs, atom.rightField, err);
    }

    atom.rightIsField = false;
    atom.literalValue = parseSqlValueToken(rhs, err);
    return err.isEmpty();
}

static QString sqlLikePatternToRegex(const QString &likeValue)
{
    QString pattern;
    pattern.reserve(likeValue.size() * 2);

    for (const QChar ch : likeValue)
    {
        if (ch == '%')
            pattern += ".*";
        else if (ch == '_')
            pattern += ".";
        else
            pattern += QRegularExpression::escape(QString(ch));
    }

    return pattern;
}

static bool atomMatchesRow(const WhereAtom &atom, const RowContext &ctx, QString &err)
{
    QString leftValue;
    if (!resolveFieldValue(atom.left, ctx, leftValue, err))
        return false;

    QString rightValue;
    if (atom.rightIsField)
    {
        if (!resolveFieldValue(atom.rightField, ctx, rightValue, err))
            return false;
    }
    else
    {
        rightValue = atom.literalValue;
    }

    if (atom.op == "LIKE")
    {
        const QString pattern = sqlLikePatternToRegex(rightValue);
        QRegularExpression likeRe("^" + pattern + "$", QRegularExpression::CaseInsensitiveOption);
        return likeRe.match(leftValue).hasMatch();
    }

    return compareValues(leftValue, rightValue, atom.op);
}

static QList<WhereAtom> parseWhereToAtoms(const QString &where, QString &err)
{
    QString tmpErr;
    const QStringList orGroups = splitByKeywordOutsideQuotes(where, "OR", tmpErr);
    if (!tmpErr.isEmpty())
    {
        err = tmpErr;
        return {};
    }

    if (orGroups.size() > 1)
    {
        err = "多表联查暂不支持 OR 条件";
        return {};
    }

    const QStringList andGroups = splitByKeywordOutsideQuotes(orGroups.first(), "AND", tmpErr);
    if (!tmpErr.isEmpty())
    {
        err = tmpErr;
        return {};
    }

    QList<WhereAtom> atoms;
    for (const QString &cond : andGroups)
    {
        WhereAtom atom;
        if (!parseWhereAtom(cond, atom, err))
            return {};
        atoms << atom;
    }

    return atoms;
}

static bool fieldBelongsToTable(const FieldRef &ref, const QString &tableName)
{
    return ref.qualified && ref.table == tableName;
}

static bool fieldBelongsToAssigned(const FieldRef &ref, const QStringList &assignedTables)
{
    return ref.qualified && assignedTables.contains(ref.table);
}

static QList<int> allRowIndices(const TableData &td)
{
    QList<int> indices;
    indices.reserve(td.rows.size());
    for (int i = 0; i < td.rows.size(); ++i)
        indices << i;
    return indices;
}

static QList<int> filterRowsForTable(
    const QString &tableName,
    const QList<int> &indices,
    const QList<WhereAtom> &atoms,
    const QStringList &assignedTables,
    RowContext &ctx,
    QString &err)
{
    QList<int> current = indices;

    for (const WhereAtom &atom : atoms)
    {
        const bool leftThis = fieldBelongsToTable(atom.left, tableName);
        const bool rightThis = atom.rightIsField && fieldBelongsToTable(atom.rightField, tableName);
        const bool leftAssigned = fieldBelongsToAssigned(atom.left, assignedTables);
        const bool rightAssigned = atom.rightIsField && fieldBelongsToAssigned(atom.rightField, assignedTables);

        const bool canFilter =
            (!atom.rightIsField && leftThis) ||
            (atom.rightIsField && leftThis && rightAssigned) ||
            (atom.rightIsField && rightThis && leftAssigned);

        if (!canFilter)
            continue;

        QList<int> kept;
        kept.reserve(current.size());

        for (int idx : current)
        {
            ctx.rowIndex[tableName] = idx;
            const bool matched = atomMatchesRow(atom, ctx, err);
            if (!err.isEmpty())
                return {};
            if (matched)
                kept << idx;
        }

        current = kept;
    }

    return current;
}

static void buildJoinRowsPruned(
    int depth,
    RowContext &ctx,
    const ParsedSelect &ps,
    const QList<WhereAtom> &atoms,
    QList<QStringList> &resultRows,
    QString &err)
{
    if (!err.isEmpty())
        return;

    if (depth >= ps.fromTables.size())
    {
        for (const WhereAtom &atom : atoms)
        {
            const bool matched = atomMatchesRow(atom, ctx, err);
            if (!err.isEmpty())
                return;
            if (!matched)
                return;
        }

        QStringList rowValues;
        rowValues.reserve(ps.selectFields.size());

        for (const QString &rawField : ps.selectFields)
        {
            FieldRef ref;
            if (!parseFieldRefToken(rawField, ref, err))
                return;

            QString value;
            if (!resolveFieldValue(ref, ctx, value, err))
                return;

            rowValues << value;
        }

        resultRows << rowValues;
        return;
    }

    const QString tableName = ps.fromTables.at(depth);
    const TableData &td = ctx.tableData.value(tableName);

    QStringList assignedTables;
    assignedTables.reserve(depth);
    for (int i = 0; i < depth; ++i)
        assignedTables << ps.fromTables.at(i);

    QList<int> indices = filterRowsForTable(tableName, allRowIndices(td), atoms, assignedTables, ctx, err);
    if (!err.isEmpty())
        return;

    for (int i : indices)
    {
        ctx.rowIndex[tableName] = i;
        buildJoinRowsPruned(depth + 1, ctx, ps, atoms, resultRows, err);
        if (!err.isEmpty())
            return;
    }
}

static bool evaluateSimpleCondition(
    const QString &condition,
    const RowContext &ctx,
    QString &err)
{
    WhereAtom atom;
    if (!parseWhereAtom(condition, atom, err))
        return false;

    return atomMatchesRow(atom, ctx, err);
}

static bool validateWhereExpression(const QString &expr, const RowContext &ctx, QString &err)
{
    QString where = expr.trimmed();
    if (where.isEmpty())
    {
        err = "WHERE 条件不能为空";
        return false;
    }

    QString tmpErr;
    const QStringList orGroups = splitByKeywordOutsideQuotes(where, "OR", tmpErr);
    if (!tmpErr.isEmpty())
    {
        err = tmpErr;
        return false;
    }

    for (const QString &orGroup : orGroups)
    {
        const QStringList andGroups = splitByKeywordOutsideQuotes(orGroup, "AND", tmpErr);
        if (!tmpErr.isEmpty())
        {
            err = tmpErr;
            return false;
        }

        for (const QString &cond : andGroups)
        {
            WhereAtom atom;
            if (!parseWhereAtom(cond, atom, err))
                return false;

            QString dummy;
            if (!resolveFieldValue(atom.left, ctx, dummy, err))
                return false;

            if (atom.rightIsField)
            {
                if (!resolveFieldValue(atom.rightField, ctx, dummy, err))
                    return false;
            }
        }
    }

    return true;
}

static bool evaluateWhereExpression(const QString &expr, const RowContext &ctx, QString &err)
{
    QString where = expr.trimmed();
    if (where.isEmpty())
        return true;

    QString tmpErr;
    const QStringList orGroups = splitByKeywordOutsideQuotes(where, "OR", tmpErr);
    if (!tmpErr.isEmpty())
    {
        err = tmpErr;
        return false;
    }

    bool any = false;

    for (const QString &orGroup : orGroups)
    {
        const QStringList andGroups = splitByKeywordOutsideQuotes(orGroup, "AND", tmpErr);
        if (!tmpErr.isEmpty())
        {
            err = tmpErr;
            return false;
        }

        bool all = true;
        for (const QString &cond : andGroups)
        {
            const bool condOk = evaluateSimpleCondition(cond, ctx, err);
            if (!err.isEmpty())
                return false;
            all = all && condOk;
        }

        any = any || all;
    }

    return any;
}

static bool validateWhereExpressionSingleTable(
    const QString &expr,
    const QStringList &headers,
    QString &err)
{
    RowContext ctx;
    ctx.tables << "single";
    TableData td;
    td.headers = headers;
    td.rows << QStringList(headers.size(), QString());
    ctx.tableData.insert("single", td);
    ctx.rowIndex.insert("single", 0);
    return validateWhereExpression(expr, ctx, err);
}

static bool evaluateWhereExpressionSingleTable(
    const QString &expr,
    const QStringList &headers,
    const QStringList &row,
    QString &err)
{
    RowContext ctx;
    ctx.tables << "single";
    TableData td;
    td.headers = headers;
    td.rows << row;
    ctx.tableData.insert("single", td);
    ctx.rowIndex.insert("single", 0);
    return evaluateWhereExpression(expr, ctx, err);
}

static bool detectKeywordTypo(const QString &word, QString &err)
{
    const QString w = word.trimmed().toUpper();
    static const QMap<QString, QString> expected = {
        {"SELECT", "SELECT"},
        {"INSERT", "INSERT"},
        {"UPDATE", "UPDATE"},
        {"DELETE", "DELETE"},
        {"FROM", "FROM"},
        {"WHERE", "WHERE"},
        {"SET", "SET"},
        {"INTO", "INTO"},
        {"VALUES", "VALUES"},
        {"ORDER", "ORDER"},
        {"BY", "BY"}};

    if (expected.contains(w))
        return false;

    const QStringList mainKeywords = {"SELECT", "INSERT", "UPDATE", "DELETE"};
    for (const QString &kw : mainKeywords)
    {
        if (w.size() >= 3 && kw.startsWith(w.left(std::min(w.size(), kw.size()))))
        {
            err = "关键词拼写错误：" + word + "，应为 " + kw;
            return true;
        }
        if (kw.startsWith(w) && w.size() >= 3 && w != kw)
        {
            err = "关键词拼写错误：" + word + "，应为 " + kw;
            return true;
        }
    }

    if (w.startsWith("SEL") && w != "SELECT")
    {
        err = "关键词拼写错误：" + word + "，应为 SELECT";
        return true;
    }
    if (w.startsWith("INS") && w != "INSERT")
    {
        err = "关键词拼写错误：" + word + "，应为 INSERT";
        return true;
    }
    if (w.startsWith("UPD") && w != "UPDATE")
    {
        err = "关键词拼写错误：" + word + "，应为 UPDATE";
        return true;
    }
    if (w.startsWith("DEL") && w != "DELETE")
    {
        err = "关键词拼写错误：" + word + "，应为 DELETE";
        return true;
    }

    return false;
}

static bool parseSelectStatement(const QString &sql, ParsedSelect &out, QString &err)
{
    const QString s = normalizeSpaces(trimTrailingSemicolons(sql));

    static const QRegularExpression headRe(
        R"(^SELECT\s+(.+?)\s+FROM\s+(.+?)(?:\s+(WHERE|ORDER)\s+(.+))?$)",
        QRegularExpression::CaseInsensitiveOption);

    const auto m = headRe.match(s);
    if (!m.hasMatch())
    {
        if (s.startsWith("SELECT", Qt::CaseInsensitive))
            err = "SELECT 语法错误，应为：select 字段列表 from 表名 [where ...] [order by ...]";
        else
            err = "语句语法错误，查询语句必须以 SELECT 开头";
        return false;
    }

    const QString fieldsText = m.captured(1).trimmed();
    const QString fromText = m.captured(2).trimmed();
    const QString tailKeyword = m.captured(3).trimmed().toUpper();
    const QString tailBody = m.captured(4).trimmed();

    QString splitErr;
    const QStringList tableTokens = splitSqlListByComma(fromText, splitErr);
    if (!splitErr.isEmpty())
    {
        err = "FROM 表名解析失败：" + splitErr;
        return false;
    }

    for (const QString &t : tableTokens)
    {
        if (!isIdentifier(t))
        {
            err = "表名语法错误：" + t;
            return false;
        }
        out.fromTables << t.trimmed().toLower();
    }

    out.multiTable = out.fromTables.size() > 1;

    if (fieldsText == "*")
    {
        if (out.multiTable)
        {
            err = "多表查询不能使用 *，请明确写出 表名.字段名";
            return false;
        }
        out.selectFields << "*";
    }
    else
    {
        if (fieldsText.contains('*'))
        {
            err = "SELECT 字段列表中不能混用 *";
            return false;
        }

        const QStringList fieldTokens = splitSqlListByComma(fieldsText, splitErr);
        if (!splitErr.isEmpty())
        {
            err = "SELECT 字段列表解析失败：" + splitErr;
            return false;
        }

        for (const QString &rawField : fieldTokens)
        {
            const QString field = rawField.trimmed();
            if (field.isEmpty())
            {
                err = "SELECT 字段列表中存在多余的逗号";
                return false;
            }

            if (field.contains(' '))
            {
                err = "SELECT 字段之间缺少逗号：" + field;
                return false;
            }

            QString tableName;
            QString fieldName;
            if (isQualifiedField(field, tableName, fieldName))
            {
                if (!isIdentifier(tableName) || !isIdentifier(fieldName))
                {
                    err = "SELECT 字段语法错误：" + field;
                    return false;
                }
            }
            else if (!isIdentifier(field))
            {
                err = "SELECT 字段语法错误：" + field;
                return false;
            }

            out.selectFields << field;
        }
    }

    if (tailKeyword.isEmpty())
        return true;

    if (tailKeyword == "WHERE")
    {
        static const QRegularExpression whereOrderRe(
            R"(^(.+?)(?:\s+ORDER\s+BY\s+((?:[A-Za-z_][A-Za-z0-9_]*\.)?[A-Za-z_][A-Za-z0-9_]*)(?:\s+(ASC|DESC))?)?$)",
            QRegularExpression::CaseInsensitiveOption);

        const auto wm = whereOrderRe.match(tailBody);
        if (!wm.hasMatch())
        {
            err = "WHERE 子句语法错误";
            return false;
        }

        out.whereClause = wm.captured(1).trimmed();
        const QString orderToken = wm.captured(2).trimmed();
        if (!orderToken.isEmpty())
        {
            QString tableName;
            QString fieldName;
            if (isQualifiedField(orderToken, tableName, fieldName))
            {
                out.orderTable = tableName;
                out.orderField = fieldName;
            }
            else
            {
                out.orderField = orderToken;
            }
            if (!wm.captured(3).trimmed().isEmpty())
                out.orderDir = wm.captured(3).trimmed().toUpper();
        }
        return true;
    }

    if (tailKeyword == "ORDER")
    {
        static const QRegularExpression orderRe(
            R"(^BY\s+((?:[A-Za-z_][A-Za-z0-9_]*\.)?[A-Za-z_][A-Za-z0-9_]*)(?:\s+(ASC|DESC))?$)",
            QRegularExpression::CaseInsensitiveOption);

        const auto om = orderRe.match(tailBody);
        if (!om.hasMatch())
        {
            err = "ORDER BY 语法错误";
            return false;
        }

        const QString orderToken = om.captured(1).trimmed();
        QString tableName;
        QString fieldName;
        if (isQualifiedField(orderToken, tableName, fieldName))
        {
            out.orderTable = tableName;
            out.orderField = fieldName;
        }
        else
        {
            out.orderField = orderToken;
        }

        if (!om.captured(2).trimmed().isEmpty())
            out.orderDir = om.captured(2).trimmed().toUpper();
        return true;
    }

    err = "SELECT 末尾只支持 WHERE 或 ORDER BY";
    return false;
}

static bool checkBalancedQuotes(const QString &sql, QString &err)
{
    bool inSingle = false;
    bool inDouble = false;

    for (int i = 0; i < sql.size(); ++i)
    {
        const QChar ch = sql[i];

        if (ch == '\'' && !inDouble)
        {
            if (inSingle && i + 1 < sql.size() && sql[i + 1] == '\'')
            {
                ++i;
                continue;
            }
            inSingle = !inSingle;
            continue;
        }

        if (ch == '"' && !inSingle)
        {
            if (inDouble && i + 1 < sql.size() && sql[i + 1] == '"')
            {
                ++i;
                continue;
            }
            inDouble = !inDouble;
        }
    }

    if (inSingle)
    {
        err = "SQL 语句中单引号未闭合";
        return false;
    }
    if (inDouble)
    {
        err = "SQL 语句中双引号未闭合";
        return false;
    }

    return true;
}

class SqlSyntaxHighlighter : public QSyntaxHighlighter
{
public:
    explicit SqlSyntaxHighlighter(QTextDocument *parent = nullptr)
        : QSyntaxHighlighter(parent)
    {
        keywordFormat.setForeground(QColor("#4338CA"));
        keywordFormat.setFontWeight(QFont::Bold);

        stringFormat.setForeground(QColor("#059669"));

        numberFormat.setForeground(QColor("#B45309"));

        operatorFormat.setForeground(QColor("#7C3AED"));

        commentFormat.setForeground(QColor("#94A3B8"));
        commentFormat.setFontItalic(true);

        functionFormat.setForeground(QColor("#0369A1"));

        static const QStringList keywords = {
            "SELECT", "FROM", "WHERE", "INSERT", "INTO", "UPDATE", "SET", "DELETE",
            "VALUES", "AND", "OR", "ORDER", "BY", "ASC", "DESC", "LIKE", "NOT", "IN"};

        for (const QString &kw : keywords)
        {
            HighlightRule rule;
            rule.pattern = QRegularExpression(
                QString("\\b%1\\b").arg(QRegularExpression::escape(kw)),
                QRegularExpression::CaseInsensitiveOption);
            rule.format = keywordFormat;
            rules << rule;
            ++keywordRuleCount;
        }

        {
            HighlightRule rule;
            rule.pattern = QRegularExpression("'(?:[^']|'')*'");
            rule.format = stringFormat;
            rules << rule;
        }
        {
            HighlightRule rule;
            rule.pattern = QRegularExpression("\"(?:[^\"]|\"\")*\"");
            rule.format = stringFormat;
            rules << rule;
        }
        {
            HighlightRule rule;
            rule.pattern = QRegularExpression(R"(\b\d+(?:\.\d+)?\b)");
            rule.format = numberFormat;
            rules << rule;
        }
        {
            HighlightRule rule;
            rule.pattern = QRegularExpression(R"(--[^\n]*)");
            rule.format = commentFormat;
            rules << rule;
        }
        {
            HighlightRule rule;
            rule.pattern = QRegularExpression(R"([=<>!]+)");
            rule.format = operatorFormat;
            rules << rule;
        }
        {
            HighlightRule rule;
            rule.pattern = QRegularExpression(
                R"(\b(?:tab_class|tab_student|tab_course|tab_score)\b)",
                QRegularExpression::CaseInsensitiveOption);
            rule.format = functionFormat;
            rules << rule;
        }
    }

    void applyTheme(bool dark)
    {
        if (dark)
        {
            keywordFormat.setForeground(QColor("#7AA2F7"));
            keywordFormat.setFontWeight(QFont::Bold);
            stringFormat.setForeground(QColor("#9ECE6A"));
            numberFormat.setForeground(QColor("#FF9E64"));
            operatorFormat.setForeground(QColor("#BB9AF7"));
            commentFormat.setForeground(QColor("#565F89"));
            functionFormat.setForeground(QColor("#2AC3DE"));
        }
        else
        {
            keywordFormat.setForeground(QColor("#4338CA"));
            keywordFormat.setFontWeight(QFont::Bold);
            stringFormat.setForeground(QColor("#059669"));
            numberFormat.setForeground(QColor("#B45309"));
            operatorFormat.setForeground(QColor("#7C3AED"));
            commentFormat.setForeground(QColor("#94A3B8"));
            functionFormat.setForeground(QColor("#0369A1"));
        }

        for (int i = 0; i < keywordRuleCount; ++i)
            rules[i].format = keywordFormat;

        const int base = keywordRuleCount;
        if (rules.size() >= base + 6)
        {
            rules[base].format = stringFormat;
            rules[base + 1].format = stringFormat;
            rules[base + 2].format = numberFormat;
            rules[base + 3].format = commentFormat;
            rules[base + 4].format = operatorFormat;
            rules[base + 5].format = functionFormat;
        }

        rehighlight();
    }

protected:
    void highlightBlock(const QString &text) override
    {
        for (const HighlightRule &rule : rules)
        {
            QRegularExpressionMatchIterator it = rule.pattern.globalMatch(text);
            while (it.hasNext())
            {
                const QRegularExpressionMatch match = it.next();
                setFormat(match.capturedStart(), match.capturedLength(), rule.format);
            }
        }
    }

private:
    struct HighlightRule
    {
        QRegularExpression pattern;
        QTextCharFormat format;
    };

    QVector<HighlightRule> rules;
    int keywordRuleCount = 0;
    QTextCharFormat keywordFormat;
    QTextCharFormat stringFormat;
    QTextCharFormat numberFormat;
    QTextCharFormat operatorFormat;
    QTextCharFormat commentFormat;
    QTextCharFormat functionFormat;
};

class DataQuerySystem : public QMainWindow
{
public:
    DataQuerySystem(QWidget *parent = nullptr)
        : QMainWindow(parent)
    {
        currentPage = 1;
        pageSize = 10;
        maxHistory = 20;

        setWindowTitle(QStringLiteral("学生信息数据管理系统"));
        setMinimumSize(1100, 760);
        resize(1400, 860);

        clipboard = QApplication::clipboard();

        QSettings themeSettings("SCJDataSystem", "StudentDataSystem");
        darkTheme = themeSettings.value("darkTheme", false).toBool();

        setupUI();
        loadHistory();

        if (sqlHistoryCombo->count() <= 1)
        {
            setSqlText("select * from tab_student");
        }

        if (!QCoreApplication::arguments().contains("--self-test") && !QCoreApplication::arguments().contains("--check-data"))
            loadCSVData("tab_student");
    }

    int checkDataFiles()
    {
        for (auto it = tableToFile().cbegin(); it != tableToFile().cend(); ++it)
        {
            TableData table;
            QString err;
            if (!loadTableData(it.key(), table, err))
            {
                qCritical().noquote() << it.key() << ":" << err;
                return 1;
            }
        }
        qInfo() << "DATA_CHECK_OK";
        return 0;
    }

    int runSelfTest()
    {
        auto execute = [this](const QString &sql, bool expected, const QString &name) {
            QString err;
            const bool actual = executeSQL(sql, err);
            if (actual != expected)
            {
                qCritical().noquote() << "SELF_TEST_FAIL" << name << err;
                return false;
            }
            return true;
        };
        if (checkDataFiles() != 0) return 1;
        if (!execute("select * from tab_student", true, "load")) return 1;
        if (!execute("insert into tab_student values('9999999999','回归测试学生','测试','101')", true, "insert")) return 1;
        if (!execute("insert into tab_student values('9999999999','重复学生','测试','101')", false, "duplicate")) return 1;
        if (!execute("insert into tab_student values('9999999998','','测试','101')", false, "empty-name")) return 1;
        if (!execute("insert into tab_student values('bad-id','非法数字','测试','101')", false, "invalid-number")) return 1;
        if (!execute("select * from tab_student where id='9999999999'", true, "query")) return 1;
        if (currentRows.size() != 1) { qCritical() << "SELF_TEST_FAIL query-count"; return 1; }
        if (!execute("update tab_student set name='回归测试学生已修改' where id='9999999999'", true, "update")) return 1;
        if (!execute("select * from tab_student where id='9999999999' and name='回归测试学生已修改'", true, "query-updated")) return 1;
        if (currentRows.size() != 1) { qCritical() << "SELF_TEST_FAIL update-count"; return 1; }
        if (!execute("insert into tab_score values('9999999999','1101','101')", false, "score-range")) return 1;
        if (!execute("delete from tab_student where id='9999999999'", true, "delete")) return 1;
        if (!execute("select * from tab_student where id='9999999999'", true, "query-deleted")) return 1;
        if (!currentRows.isEmpty()) { qCritical() << "SELF_TEST_FAIL delete-count"; return 1; }
        if (!execute("", false, "empty-sql")) return 1;
        if (!execute("select * from tab_student where id='not-found'", true, "not-found")) return 1;
        if (!currentRows.isEmpty()) { qCritical() << "SELF_TEST_FAIL not-found-count"; return 1; }
        qInfo() << "SELF_TEST_OK";
        return 0;
    }

private:
    QTableView *tableView = nullptr;
    QComboBox *sqlHistoryCombo = nullptr;
    QPlainTextEdit *sqlEditor = nullptr;
    SqlSyntaxHighlighter *sqlHighlighter = nullptr;
    QPushButton *clearSqlBtn = nullptr;
    QPushButton *formatSqlBtn = nullptr;
    QPushButton *queryBtn = nullptr;
    QPushButton *exportBtn = nullptr;
    QPushButton *prevBtn = nullptr;
    QPushButton *nextBtn = nullptr;
    QLabel *pageLabel = nullptr;
    QLabel *statusLabel = nullptr;
    QLabel *titleLabel = nullptr;
    QStandardItemModel *model = nullptr;
    QList<QStringList> currentRows;
    QStringList currentHeaders;
    QPushButton *pageJumpBtn = nullptr;
    QLineEdit *pageJumpEdit = nullptr;
    QLabel *pageJumpLabel = nullptr;
    QPushButton *themeToggleBtn = nullptr;
    QFrame *leftFrame = nullptr;
    QFrame *leftDividerLine = nullptr;
    QFrame *bottomFrame = nullptr;
    QFrame *sqlInputFrame = nullptr;
    QLabel *leftTitle = nullptr;
    QLabel *errorTitle = nullptr;
    QLabel *sqlInputLabel = nullptr;
    bool darkTheme = false;
    int currentPage;
    int pageSize;
    int maxHistory;
    QListWidget *sqlExampleList = nullptr;
    QListWidget *sqlErrorList = nullptr;
    QClipboard *clipboard = nullptr;

    static const QMap<QString, QString> &tableToFile()
    {
        static const QMap<QString, QString> map = {
            {"tab_student", "tab_student.csv"},
            {"tab_course", "tab_course.csv"},
            {"tab_score", "tab_score.csv"},
            {"tab_class", "tab_class.csv"}};
        return map;
    }

    static QList<SqlSampleItem> exampleSQLs()
    {
        return {
            {QStringLiteral("单表：查询全部班级"), "select * from tab_class"},
            {QStringLiteral("单表：按班级筛选学生"), "select id,name from tab_student where clazz_id='101'"},
            {QStringLiteral("单表：查询3班学生"), "select id,name from tab_student where clazz_id='103'"},
            {QStringLiteral("单表：模糊查询姓名"), "select id,name from tab_student where name like '%孙%'"},
            {QStringLiteral("单表：查询90分以上成绩"), "select stu_id,course_id,result from tab_score where result >= 90"},
            {QStringLiteral("双表：班级名称+学生姓名"), "select tab_class.name,tab_student.name from tab_class,tab_student where tab_class.id=tab_student.clazz_id and tab_class.id='101'"},
            {QStringLiteral("双表：学生姓名+成绩分数"), "select tab_student.name,tab_score.result from tab_student,tab_score where tab_score.stu_id=tab_student.id and tab_student.id='2025754102'"},
            {QStringLiteral("双表：103班学生名单"), "select tab_class.name,tab_student.name,tab_student.id from tab_class,tab_student where tab_class.id='103' and tab_student.clazz_id=tab_class.id"},
            {QStringLiteral("三表：101班数据结构成绩"), "select tab_student.name,tab_course.name,tab_score.result from tab_student,tab_course,tab_score where tab_student.clazz_id='101' and tab_score.stu_id=tab_student.id and tab_score.course_id=tab_course.id and tab_course.name='数据结构'"},
            {QStringLiteral("三表：指定学生各科成绩"), "select tab_student.name,tab_course.name,tab_score.result from tab_student,tab_course,tab_score where tab_student.id='2025754102' and tab_score.stu_id=tab_student.id and tab_score.course_id=tab_course.id"},
            {QStringLiteral("四表：101班C语言成绩"), "select tab_class.name,tab_student.name,tab_course.name,tab_score.result from tab_class,tab_student,tab_course,tab_score where tab_class.id='101' and tab_course.name='C语言程序设计' and tab_student.clazz_id=tab_class.id and tab_score.stu_id=tab_student.id and tab_score.course_id=tab_course.id"},
            {QStringLiteral("四表：102班高等数学成绩"), "select tab_class.name,tab_student.name,tab_course.name,tab_score.result from tab_class,tab_student,tab_course,tab_score where tab_class.id='102' and tab_course.name='高等数学' and tab_student.clazz_id=tab_class.id and tab_score.stu_id=tab_student.id and tab_score.course_id=tab_course.id"},
            {QStringLiteral("四表：101班不及格记录"), "select tab_class.name,tab_student.name,tab_course.name,tab_score.result from tab_class,tab_student,tab_course,tab_score where tab_class.id='101' and tab_student.clazz_id=tab_class.id and tab_score.stu_id=tab_student.id and tab_score.course_id=tab_course.id and tab_score.result < 60"},
            {QStringLiteral("更新已有学生姓名"), "update tab_student set name='陈诗梵（演示）' where id='2025754102'"},
            {QStringLiteral("验证更新：查看修改后学生"), "select id,name,sex,clazz_id from tab_student where id='2025754102'"},
            {QStringLiteral("删除指定成绩记录"), "delete from tab_score where stu_id='2025754103' and course_id='1106'"},
            {QStringLiteral("验证删除：确认成绩已删除"), "select stu_id,course_id,result from tab_score where stu_id='2025754103' and course_id='1106'"},
            {QStringLiteral("插入测试学生记录"), "insert into tab_student values('8888888888','课设测试','暂无','101')"},
            {QStringLiteral("验证插入：查看新增学生"), "select id,name,sex,clazz_id from tab_student where id='8888888888'"}};
    }

    static QList<SqlSampleItem> errorSQLs()
    {
        return {
            {QStringLiteral("关键词拼写错误"), "selct * from tab_student"},
            {QStringLiteral("表不存在"), "select id,name from tb"},
            {QStringLiteral("字段列表多余逗号"), "select id,name, from tab_class"},
            {QStringLiteral("字段名写错"), "select id,na from tab_class"},
            {QStringLiteral("字段间缺少逗号"), "select id name from tab_student"},
            {QStringLiteral("字段不存在"), "select age from tab_student"},
            {QStringLiteral("中文值未加引号"), "select id,name from tab_student where sex=男"},
            {QStringLiteral("引号未闭合"), "select * from tab_student where name='张三"},
            {QStringLiteral("值含空格未加引号"), "select * from tab_student where name=张 三"},
            {QStringLiteral("WHERE字段不存在"), "select * from tab_student where score >= 60"},
            {QStringLiteral("比较运算符后缺值"), "select * from tab_score where result >="},
            {QStringLiteral("SELECT不能混用*"), "select *,name from tab_student"},
            {QStringLiteral("UPDATE缺少WHERE"), "update tab_student set name='张三'"},
            {QStringLiteral("DELETE缺少WHERE"), "delete from tab_score"},
            {QStringLiteral("VALUES个数不匹配"), "insert into tab_student values('1','张三','男')"}};
    }

    void populateSqlSampleList(QListWidget *list, const QList<SqlSampleItem> &items, bool isErrorList)
    {
        for (const SqlSampleItem &sample : items)
        {
            auto *item = new QListWidgetItem(list);
            item->setData(Qt::UserRole, sample.sql);
            item->setToolTip(sample.desc + "\n" + sample.sql);

            QWidget *card = new QWidget;
            card->setObjectName(isErrorList ? "errorCard" : "exampleCard");

            QVBoxLayout *cardLayout = new QVBoxLayout(card);
            cardLayout->setContentsMargins(8, 6, 8, 6);
            cardLayout->setSpacing(3);

            QLabel *descLabel = new QLabel(sample.desc);
            descLabel->setWordWrap(true);

            QLabel *sqlLabel = new QLabel(sample.sql);
            sqlLabel->setWordWrap(true);
            sqlLabel->setTextInteractionFlags(Qt::TextSelectableByMouse);

            if (isErrorList)
            {
                if (darkTheme)
                {
                    card->setStyleSheet(R"(
                        QWidget#errorCard{
                            background:#2A1F1F;
                            border:1px solid #7F1D1D;
                            border-radius:8px;
                        }
                    )");
                    descLabel->setStyleSheet("font-size:12px;font-weight:700;color:#FCA5A5;");
                    sqlLabel->setStyleSheet(
                        "font-family:'Consolas','Courier New',monospace;font-size:10px;color:#F87171;");
                }
                else
                {
                    card->setStyleSheet(R"(
                        QWidget#errorCard{
                            background:#FFF5F5;
                            border:1px solid #FECACA;
                            border-radius:8px;
                        }
                    )");
                    descLabel->setStyleSheet("font-size:12px;font-weight:700;color:#991B1B;");
                    sqlLabel->setStyleSheet(
                        "font-family:'Consolas','Courier New',monospace;font-size:10px;color:#B91C1C;");
                }
            }
            else
            {
                if (darkTheme)
                {
                    card->setStyleSheet(R"(
                        QWidget#exampleCard{
                            background:#1E2030;
                            border:1px solid #414868;
                            border-radius:8px;
                        }
                    )");
                    descLabel->setStyleSheet("font-size:12px;font-weight:700;color:#A9B1D6;");
                    sqlLabel->setStyleSheet(
                        "font-family:'Consolas','Courier New',monospace;font-size:10px;color:#787C99;");
                }
                else
                {
                    card->setStyleSheet(R"(
                        QWidget#exampleCard{
                            background:#F5F7FF;
                            border:1px solid #E0E7FF;
                            border-radius:8px;
                        }
                    )");
                    descLabel->setStyleSheet("font-size:12px;font-weight:700;color:#312E81;");
                    sqlLabel->setStyleSheet(
                        "font-family:'Consolas','Courier New',monospace;font-size:10px;color:#475569;");
                }
            }

            cardLayout->addWidget(descLabel);
            cardLayout->addWidget(sqlLabel);

            item->setSizeHint(card->sizeHint() + QSize(0, 4));
            list->setItemWidget(item, card);
        }
    }

    int totalPageCount() const
    {
        return currentRows.isEmpty() ? 1 : ((currentRows.size() + pageSize - 1) / pageSize);
    }

    void refreshSqlSampleLists()
    {
        if (!sqlExampleList || !sqlErrorList)
            return;

        sqlExampleList->clear();
        sqlErrorList->clear();
        populateSqlSampleList(sqlExampleList, exampleSQLs(), false);
        populateSqlSampleList(sqlErrorList, errorSQLs(), true);
    }

    void applyTheme()
    {
        if (darkTheme)
        {
            setStyleSheet("QMainWindow{background:#1A1B26;}");
            QPalette palette;
            palette.setColor(QPalette::Window, QColor("#1A1B26"));
            palette.setColor(QPalette::Base, QColor("#16161E"));
            palette.setColor(QPalette::Text, QColor("#C0CAF5"));
            palette.setColor(QPalette::Button, QColor("#24283B"));
            palette.setColor(QPalette::ButtonText, QColor("#C0CAF5"));
            palette.setColor(QPalette::Highlight, QColor("#7AA2F7"));
            palette.setColor(QPalette::HighlightedText, QColor("#1A1B26"));
            qApp->setPalette(palette);

            leftFrame->setStyleSheet(R"(
                QFrame{
                    background: qlineargradient(x1:0,y1:0,x2:0,y2:1, stop:0 #24283B, stop:1 #1F2335);
                    border-radius:18px;
                    border:1px solid #414868;
                }
            )");
            leftTitle->setStyleSheet("font-size:14px;font-weight:700;color:#C0CAF5;padding:2px 0;");
            errorTitle->setStyleSheet("font-size:13px;font-weight:700;color:#FCA5A5;padding:2px 0;");
            leftDividerLine->setStyleSheet("background:#414868;border:none;");

            sqlExampleList->setStyleSheet(R"(
                QListWidget{border:none;background:transparent;outline:none;}
                QListWidget::item{margin:3px 0;border:none;background:transparent;}
                QListWidget::item:hover QWidget#exampleCard{background:#2A2F45;border:1px solid #565F89;}
                QListWidget::item:selected QWidget#exampleCard{background:#343B58;border:1px solid #7AA2F7;}
                QScrollBar:vertical{background:transparent;width:8px;margin:0;}
                QScrollBar::handle:vertical{background:#414868;border-radius:4px;min-height:24px;}
                QScrollBar::handle:vertical:hover{background:#565F89;}
                QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical{height:0;}
            )");
            sqlErrorList->setStyleSheet(R"(
                QListWidget{border:none;background:transparent;outline:none;}
                QListWidget::item{margin:3px 0;border:none;background:transparent;}
                QListWidget::item:hover QWidget#errorCard{background:#3B2525;border:1px solid #991B1B;}
                QListWidget::item:selected QWidget#errorCard{background:#4C2A2A;border:1px solid #F87171;}
                QScrollBar:vertical{background:transparent;width:8px;margin:0;}
                QScrollBar::handle:vertical{background:#7F1D1D;border-radius:4px;min-height:24px;}
                QScrollBar::handle:vertical:hover{background:#991B1B;}
                QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical{height:0;}
            )");

            titleLabel->setStyleSheet(R"(
                QLabel{
                    background: qlineargradient(x1:0,y1:0,x2:1,y2:0, stop:0 #24283B, stop:0.5 #343B58, stop:1 #414868);
                    color:#C0CAF5;
                    font-size:22px;
                    font-weight:700;
                    border-radius:14px;
                    border:1px solid #565F89;
                    padding:8px 16px;
                }
            )");

            tableView->setStyleSheet(R"(
                QTableView{
                    background:#1F2335;
                    border:none;
                    border-radius:14px;
                    alternate-background-color:#24283B;
                    padding:6px;
                    font-size:13px;
                    color:#C0CAF5;
                    border:1px solid #414868;
                    gridline-color:#414868;
                }
                QTableView::item{padding:6px 8px;border:none;}
                QTableView::item:hover{background:#2A2F45;}
                QTableView::item:selected{background:#343B58;color:#7AA2F7;}
                QHeaderView::section{
                    background: qlineargradient(x1:0,y1:0,x2:0,y2:1, stop:0 #343B58, stop:1 #2A2F45);
                    color:#A9B1D6;
                    padding:12px;
                    font-weight:700;
                    border:none;
                    border-bottom:2px solid #565F89;
                }
            )");

            bottomFrame->setStyleSheet(R"(
                QFrame{
                    background: qlineargradient(x1:0,y1:0,x2:0,y2:1, stop:0 #24283B, stop:1 #1F2335);
                    border-radius:18px;
                    border:1px solid #414868;
                }
            )");
            sqlInputLabel->setStyleSheet("font-size:15px;font-weight:700;color:#A9B1D6;padding:0 2px;");
            sqlInputFrame->setStyleSheet(R"(
                QFrame{background:#16161E;border:1px solid #414868;border-radius:12px;}
                QFrame:focus-within{border:2px solid #7AA2F7;}
            )");
            sqlEditor->setStyleSheet(R"(
                QPlainTextEdit{
                    background:transparent;
                    border:none;
                    padding:6px 14px 10px 14px;
                    font-family:'Consolas','Courier New',monospace;
                    font-size:15px;
                    color:#C0CAF5;
                }
                QScrollBar:vertical{background:transparent;width:10px;margin:4px 2px 4px 0;}
                QScrollBar::handle:vertical{background:#414868;border-radius:5px;min-height:24px;}
                QScrollBar::handle:vertical:hover{background:#565F89;}
                QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical{height:0;}
            )");
            sqlHistoryCombo->setStyleSheet(R"(
                QComboBox{
                    background:#343B58;
                    border:none;
                    border-left:1px solid #414868;
                    border-top-right-radius:12px;
                    border-bottom-right-radius:12px;
                    padding:0;
                    font-size:12px;
                    color:#7AA2F7;
                }
                QComboBox:hover{background:#414868;}
                QComboBox::drop-down{subcontrol-origin:padding;subcontrol-position:top right;width:48px;border:none;background:transparent;}
                QComboBox::down-arrow{
                    width:14px;height:14px;image:none;
                    border-left:6px solid transparent;border-right:6px solid transparent;
                    border-top:8px solid #7AA2F7;margin-right:14px;
                }
                QComboBox QAbstractItemView{
                    background:#1F2335;color:#C0CAF5;border:1px solid #414868;
                    selection-background-color:#343B58;selection-color:#7AA2F7;
                    font-family:'Consolas','Courier New',monospace;font-size:13px;min-width:520px;
                }
            )");

            clearSqlBtn->setStyleSheet(R"(
                QPushButton{background:#1F2335;color:#787C99;border:2px solid #414868;border-radius:8px;font-size:14px;font-weight:700;}
                QPushButton:hover{background:#24283B;color:#A9B1D6;border-color:#565F89;}
                QPushButton:pressed{background:#16161E;}
            )");
            formatSqlBtn->setStyleSheet(R"(
                QPushButton{background:#1F2335;color:#7AA2F7;border:2px solid #565F89;border-radius:8px;font-size:14px;font-weight:700;}
                QPushButton:hover{background:#24283B;border-color:#7AA2F7;}
                QPushButton:pressed{background:#16161E;}
            )");
            queryBtn->setStyleSheet(R"(
                QPushButton{
                    background: qlineargradient(x1:0,y1:0,x2:1,y2:0, stop:0 #565F89, stop:1 #7AA2F7);
                    color:#1A1B26;border:none;border-radius:8px;font-size:14px;font-weight:700;
                }
                QPushButton:hover{background: qlineargradient(x1:0,y1:0,x2:1,y2:0, stop:0 #414868, stop:1 #565F89);color:#C0CAF5;}
                QPushButton:pressed{background:#343B58;color:#A9B1D6;}
                QPushButton:disabled{background:#24283B;color:#565F89;}
            )");

            prevBtn->setStyleSheet(queryBtn->styleSheet());
            nextBtn->setStyleSheet(queryBtn->styleSheet());
            exportBtn->setStyleSheet(formatSqlBtn->styleSheet());
            pageJumpBtn->setStyleSheet(formatSqlBtn->styleSheet());
            pageLabel->setStyleSheet("font-size:14px;font-weight:700;color:#7AA2F7;");
            pageJumpLabel->setStyleSheet("font-size:13px;font-weight:700;color:#787C99;");
            pageJumpEdit->setStyleSheet(R"(
                QLineEdit{
                    background:#16161E;color:#C0CAF5;border:1px solid #414868;border-radius:8px;
                    padding:4px 8px;font-size:13px;font-weight:700;
                }
                QLineEdit:focus{border:2px solid #7AA2F7;}
            )");
            statusLabel->setStyleSheet(R"(
                font-size:13px;color:#7AA2F7;background:#1F2335;padding:6px 12px;border-radius:8px;border:1px solid #414868;
            )");
            themeToggleBtn->setStyleSheet(R"(
                QPushButton{background:#343B58;color:#C0CAF5;border:1px solid #565F89;border-radius:10px;font-size:13px;font-weight:700;padding:0 12px;}
                QPushButton:hover{background:#414868;border-color:#7AA2F7;}
            )");
            themeToggleBtn->setText(QStringLiteral("浅色模式"));
        }
        else
        {
            setStyleSheet("QMainWindow{background:#EEF2FF;}");
            QPalette palette;
            palette.setColor(QPalette::Window, QColor("#EEF2FF"));
            palette.setColor(QPalette::Base, QColor("#FFFFFF"));
            palette.setColor(QPalette::Text, QColor("#1E293B"));
            palette.setColor(QPalette::Button, QColor("#FFFFFF"));
            palette.setColor(QPalette::ButtonText, QColor("#312E81"));
            palette.setColor(QPalette::Highlight, QColor("#6366F1"));
            palette.setColor(QPalette::HighlightedText, QColor("#FFFFFF"));
            qApp->setPalette(palette);

            leftFrame->setStyleSheet(R"(
                QFrame{
                    background: qlineargradient(x1:0,y1:0,x2:0,y2:1, stop:0 #FFFFFF, stop:1 #F8FAFF);
                    border-radius:18px;
                    border:1px solid #C7D2FE;
                }
            )");
            leftTitle->setStyleSheet("font-size:14px;font-weight:700;color:#312E81;padding:2px 0;");
            errorTitle->setStyleSheet("font-size:13px;font-weight:700;color:#B91C1C;padding:2px 0;");
            leftDividerLine->setStyleSheet("background:#E0E7FF;border:none;");

            sqlExampleList->setStyleSheet(R"(
                QListWidget{border:none;background:transparent;outline:none;}
                QListWidget::item{margin:3px 0;border:none;background:transparent;}
                QListWidget::item:hover QWidget#exampleCard{background:#EEF2FF;border:1px solid #A5B4FC;}
                QListWidget::item:selected QWidget#exampleCard{background:#E0E7FF;border:1px solid #6366F1;}
                QScrollBar:vertical{background:transparent;width:8px;margin:0;}
                QScrollBar::handle:vertical{background:#C7D2FE;border-radius:4px;min-height:24px;}
                QScrollBar::handle:vertical:hover{background:#A5B4FC;}
                QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical{height:0;}
            )");
            sqlErrorList->setStyleSheet(R"(
                QListWidget{border:none;background:transparent;outline:none;}
                QListWidget::item{margin:3px 0;border:none;background:transparent;}
                QListWidget::item:hover QWidget#errorCard{background:#FEE2E2;border:1px solid #FCA5A5;}
                QListWidget::item:selected QWidget#errorCard{background:#FECACA;border:1px solid #EF4444;}
                QScrollBar:vertical{background:transparent;width:8px;margin:0;}
                QScrollBar::handle:vertical{background:#FECACA;border-radius:4px;min-height:24px;}
                QScrollBar::handle:vertical:hover{background:#FCA5A5;}
                QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical{height:0;}
            )");

            titleLabel->setStyleSheet(R"(
                QLabel{
                    background: qlineargradient(x1:0,y1:0,x2:1,y2:0, stop:0 #4F46E5, stop:0.5 #6366F1, stop:1 #818CF8);
                    color:#FFFFFF;
                    font-size:22px;
                    font-weight:700;
                    border-radius:14px;
                    border:1px solid #4338CA;
                    padding:8px 16px;
                }
            )");

            tableView->setStyleSheet(R"(
                QTableView{
                    background:white;
                    border:none;
                    border-radius:14px;
                    alternate-background-color:#F8FAFF;
                    padding:6px;
                    font-size:13px;
                    color:#1E293B;
                    border:1px solid #E0E7FF;
                    gridline-color:#E2E8F0;
                }
                QTableView::item{padding:6px 8px;border:none;}
                QTableView::item:hover{background:#EEF2FF;}
                QTableView::item:selected{background:#C7D2FE;color:#312E81;}
                QHeaderView::section{
                    background: qlineargradient(x1:0,y1:0,x2:0,y2:1, stop:0 #EEF2FF, stop:1 #E0E7FF);
                    color:#3730A3;
                    padding:12px;
                    font-weight:700;
                    border:none;
                    border-bottom:2px solid #A5B4FC;
                }
            )");

            bottomFrame->setStyleSheet(R"(
                QFrame{
                    background: qlineargradient(x1:0,y1:0,x2:0,y2:1, stop:0 #FFFFFF, stop:1 #F8FAFF);
                    border-radius:18px;
                    border:1px solid #C7D2FE;
                }
            )");
            sqlInputLabel->setStyleSheet("font-size:15px;font-weight:700;color:#312E81;padding:0 2px;");
            sqlInputFrame->setStyleSheet(R"(
                QFrame{background:#FFFFFF;border:1px solid #C7D2FE;border-radius:12px;}
                QFrame:focus-within{border:2px solid #6366F1;}
            )");
            sqlEditor->setStyleSheet(R"(
                QPlainTextEdit{
                    background:transparent;
                    border:none;
                    padding:6px 14px 10px 14px;
                    font-family:'Consolas','Courier New',monospace;
                    font-size:15px;
                    color:#1E293B;
                }
                QScrollBar:vertical{background:transparent;width:10px;margin:4px 2px 4px 0;}
                QScrollBar::handle:vertical{background:#C7D2FE;border-radius:5px;min-height:24px;}
                QScrollBar::handle:vertical:hover{background:#A5B4FC;}
                QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical{height:0;}
            )");
            sqlHistoryCombo->setStyleSheet(R"(
                QComboBox{
                    background:#DBEAFE;border:none;border-left:1px solid #BFDBFE;
                    border-top-right-radius:12px;border-bottom-right-radius:12px;
                    padding:0;font-size:12px;color:#4338CA;
                }
                QComboBox:hover{background:#BFDBFE;}
                QComboBox::drop-down{subcontrol-origin:padding;subcontrol-position:top right;width:48px;border:none;background:transparent;}
                QComboBox::down-arrow{
                    width:14px;height:14px;image:none;
                    border-left:6px solid transparent;border-right:6px solid transparent;
                    border-top:8px solid #4338CA;margin-right:14px;
                }
                QComboBox QAbstractItemView{
                    background:white;color:#1E293B;border:1px solid #BFDBFE;
                    selection-background-color:#DBEAFE;selection-color:#312E81;
                    font-family:'Consolas','Courier New',monospace;font-size:13px;min-width:520px;
                }
            )");

            clearSqlBtn->setStyleSheet(R"(
                QPushButton{background:#FFFFFF;color:#64748B;border:2px solid #CBD5E1;border-radius:8px;font-size:14px;font-weight:700;}
                QPushButton:hover{background:#F8FAFC;color:#475569;border-color:#94A3B8;}
                QPushButton:pressed{background:#F1F5F9;}
            )");
            formatSqlBtn->setStyleSheet(R"(
                QPushButton{background:#FFFFFF;color:#4338CA;border:2px solid #6366F1;border-radius:8px;font-size:14px;font-weight:700;}
                QPushButton:hover{background:#EEF2FF;border-color:#4338CA;}
                QPushButton:pressed{background:#E0E7FF;}
            )");
            queryBtn->setStyleSheet(R"(
                QPushButton{
                    background: qlineargradient(x1:0,y1:0,x2:1,y2:0, stop:0 #4F46E5, stop:1 #6366F1);
                    color:white;border:none;border-radius:8px;font-size:14px;font-weight:700;
                }
                QPushButton:hover{background: qlineargradient(x1:0,y1:0,x2:1,y2:0, stop:0 #4338CA, stop:1 #4F46E5);}
                QPushButton:pressed{background:#3730A3;}
                QPushButton:disabled{background:#C7D2FE;color:#EEF2FF;}
            )");

            prevBtn->setStyleSheet(queryBtn->styleSheet());
            nextBtn->setStyleSheet(queryBtn->styleSheet());
            exportBtn->setStyleSheet(formatSqlBtn->styleSheet());
            pageJumpBtn->setStyleSheet(formatSqlBtn->styleSheet());
            pageLabel->setStyleSheet("font-size:14px;font-weight:700;color:#4338CA;");
            pageJumpLabel->setStyleSheet("font-size:13px;font-weight:700;color:#64748B;");
            pageJumpEdit->setStyleSheet(R"(
                QLineEdit{
                    background:#FFFFFF;color:#1E293B;border:1px solid #C7D2FE;border-radius:8px;
                    padding:4px 8px;font-size:13px;font-weight:700;
                }
                QLineEdit:focus{border:2px solid #6366F1;}
            )");
            statusLabel->setStyleSheet(R"(
                font-size:13px;color:#6366F1;background:#EEF2FF;padding:6px 12px;border-radius:8px;
            )");
            themeToggleBtn->setStyleSheet(R"(
                QPushButton{background:#FFFFFF;color:#4338CA;border:1px solid #C7D2FE;border-radius:10px;font-size:13px;font-weight:700;padding:0 12px;}
                QPushButton:hover{background:#EEF2FF;border-color:#6366F1;}
            )");
            themeToggleBtn->setText(QStringLiteral("深色模式"));
        }

        if (sqlHighlighter)
            sqlHighlighter->applyTheme(darkTheme);

        refreshSqlSampleLists();
    }

    void toggleTheme()
    {
        darkTheme = !darkTheme;
        QSettings settings("SCJDataSystem", "StudentDataSystem");
        settings.setValue("darkTheme", darkTheme);
        applyTheme();
        statusLabel->setText(darkTheme ? QStringLiteral("已切换为深色护眼模式")
                                       : QStringLiteral("已切换为浅色模式"));
    }

    void setupUI()
    {
        QWidget *centralWidget = new QWidget(this);
        setCentralWidget(centralWidget);

        QHBoxLayout *mainHLayout = new QHBoxLayout(centralWidget);
        mainHLayout->setContentsMargins(14, 14, 14, 14);
        mainHLayout->setSpacing(14);

        leftFrame = new QFrame;
        leftFrame->setFixedWidth(300);

        QGraphicsDropShadowEffect *leftShadow = new QGraphicsDropShadowEffect(this);
        leftShadow->setBlurRadius(24);
        leftShadow->setOffset(0, 4);
        leftShadow->setColor(QColor(79, 70, 229, 35));
        leftFrame->setGraphicsEffect(leftShadow);

        QVBoxLayout *leftLayout = new QVBoxLayout(leftFrame);
        leftLayout->setContentsMargins(12, 12, 12, 12);
        leftLayout->setSpacing(10);

        leftTitle = new QLabel(QStringLiteral("📘 常用 SQL（点击填充）"));
        leftLayout->addWidget(leftTitle);

        sqlExampleList = new QListWidget;
        sqlExampleList->setSpacing(4);
        connect(sqlExampleList, &QListWidget::itemClicked, this, [this](QListWidgetItem *item) {
            if (!item)
                return;
            const QString sql = item->data(Qt::UserRole).toString().trimmed();
            if (sql.isEmpty())
                return;
            setSqlText(sql);
            copyToClipboard(sql);
            statusLabel->setText(QStringLiteral("已填充：%1").arg(item->toolTip().section('\n', 0, 0)));
        });
        leftLayout->addWidget(sqlExampleList, 1);

        leftDividerLine = new QFrame;
        leftDividerLine->setFrameShape(QFrame::HLine);
        leftDividerLine->setFixedHeight(1);
        leftLayout->addWidget(leftDividerLine);

        errorTitle = new QLabel(QStringLiteral("⚠ 错误样例（点击测试）"));
        leftLayout->addWidget(errorTitle);

        sqlErrorList = new QListWidget;
        sqlErrorList->setSpacing(4);
        connect(sqlErrorList, &QListWidget::itemClicked, this, [this](QListWidgetItem *item) {
            if (!item)
                return;
            const QString sql = item->data(Qt::UserRole).toString().trimmed();
            if (sql.isEmpty())
                return;
            setSqlText(sql);
            copyToClipboard(sql);
            statusLabel->setText(QStringLiteral("已填充错误样例：%1").arg(item->toolTip().section('\n', 0, 0)));
        });
        leftLayout->addWidget(sqlErrorList, 1);

        QVBoxLayout *mainVLayout = new QVBoxLayout;
        mainVLayout->setSpacing(12);

        titleLabel = new QLabel(QStringLiteral("学生信息数据管理系统"));
        titleLabel->setAlignment(Qt::AlignCenter);
        titleLabel->setMinimumHeight(56);

        themeToggleBtn = new QPushButton;
        themeToggleBtn->setFixedSize(108, 40);
        themeToggleBtn->setCursor(Qt::PointingHandCursor);
        themeToggleBtn->setToolTip(QStringLiteral("切换浅色 / 深色界面主题"));
        connect(themeToggleBtn, &QPushButton::clicked, this, [this]() {
            toggleTheme();
        });

        QHBoxLayout *titleRowLayout = new QHBoxLayout;
        titleRowLayout->setSpacing(10);
        titleRowLayout->addWidget(titleLabel, 1);
        titleRowLayout->addWidget(themeToggleBtn, 0, Qt::AlignRight | Qt::AlignVCenter);

        QGraphicsDropShadowEffect *titleShadow = new QGraphicsDropShadowEffect(this);
        titleShadow->setBlurRadius(24);
        titleShadow->setOffset(0, 4);
        titleShadow->setColor(QColor(79, 70, 229, 45));
        titleLabel->setGraphicsEffect(titleShadow);

        mainVLayout->addLayout(titleRowLayout);

        tableView = new QTableView;
        model = new QStandardItemModel(this);
        tableView->setModel(model);
        tableView->setAlternatingRowColors(true);
        tableView->setSelectionBehavior(QAbstractItemView::SelectRows);
        tableView->setSelectionMode(QAbstractItemView::SingleSelection);
        tableView->setEditTriggers(QAbstractItemView::NoEditTriggers);
        tableView->verticalHeader()->setVisible(false);
        tableView->verticalHeader()->setDefaultSectionSize(36);
        tableView->horizontalHeader()->setDefaultAlignment(Qt::AlignCenter);
        tableView->horizontalHeader()->setMinimumSectionSize(72);
        tableView->horizontalHeader()->setDefaultSectionSize(120);
        tableView->horizontalHeader()->setSectionResizeMode(QHeaderView::Stretch);
        tableView->horizontalHeader()->setStretchLastSection(false);
        tableView->setShowGrid(true);
        tableView->setWordWrap(false);
        tableView->setHorizontalScrollMode(QAbstractItemView::ScrollPerPixel);

        QGraphicsDropShadowEffect *tableShadow = new QGraphicsDropShadowEffect(this);
        tableShadow->setBlurRadius(24);
        tableShadow->setOffset(0, 4);
        tableShadow->setColor(QColor(99, 102, 241, 30));
        tableView->setGraphicsEffect(tableShadow);

        mainVLayout->addWidget(tableView, 1);

        bottomFrame = new QFrame;
        bottomFrame->setMinimumHeight(280);

        QGraphicsDropShadowEffect *bottomShadow = new QGraphicsDropShadowEffect(this);
        bottomShadow->setBlurRadius(24);
        bottomShadow->setOffset(0, 4);
        bottomShadow->setColor(QColor(79, 70, 229, 35));
        bottomFrame->setGraphicsEffect(bottomShadow);

        QVBoxLayout *bottomLayout = new QVBoxLayout(bottomFrame);
        bottomLayout->setContentsMargins(16, 16, 16, 16);
        bottomLayout->setSpacing(14);

        sqlInputLabel = new QLabel(QStringLiteral("SQL 语句输入"));
        bottomLayout->addWidget(sqlInputLabel);

        QHBoxLayout *inputLayout = new QHBoxLayout;
        inputLayout->setSpacing(12);
        inputLayout->setAlignment(Qt::AlignTop);

        const int sqlAreaHeight = 120;

        sqlInputFrame = new QFrame;
        sqlInputFrame->setFixedHeight(sqlAreaHeight);
        sqlInputFrame->setSizePolicy(QSizePolicy::Expanding, QSizePolicy::Fixed);

        QHBoxLayout *sqlInputInner = new QHBoxLayout(sqlInputFrame);
        sqlInputInner->setContentsMargins(0, 0, 0, 0);
        sqlInputInner->setSpacing(0);

        sqlEditor = new QPlainTextEdit;
        sqlEditor->setPlaceholderText(
            QStringLiteral("请输入 SQL 语句，支持多行显示（右侧淡蓝按钮可查看历史记录）"));
        sqlEditor->setFrameShape(QFrame::NoFrame);
        sqlEditor->setSizePolicy(QSizePolicy::Expanding, QSizePolicy::Expanding);
        sqlEditor->setLineWrapMode(QPlainTextEdit::WidgetWidth);
        sqlEditor->setVerticalScrollBarPolicy(Qt::ScrollBarAsNeeded);
        sqlEditor->setHorizontalScrollBarPolicy(Qt::ScrollBarAlwaysOff);
        sqlEditor->setTabChangesFocus(true);
        sqlEditor->document()->setDocumentMargin(2);
        sqlEditor->setCenterOnScroll(false);
        sqlHighlighter = new SqlSyntaxHighlighter(sqlEditor->document());

        sqlHistoryCombo = new QComboBox;
        sqlHistoryCombo->setEditable(false);
        sqlHistoryCombo->setInsertPolicy(QComboBox::NoInsert);
        sqlHistoryCombo->setFixedWidth(48);
        sqlHistoryCombo->setSizePolicy(QSizePolicy::Fixed, QSizePolicy::Expanding);
        sqlHistoryCombo->setToolTip(QStringLiteral("历史 SQL 记录"));
        initHistoryComboHeader();

        connect(sqlHistoryCombo, QOverload<int>::of(&QComboBox::activated), this, [this](int index) {
            if (index <= 0)
                return;
            setSqlText(sqlHistoryCombo->itemText(index));
            sqlHistoryCombo->setCurrentIndex(0);
        });

        sqlInputInner->addWidget(sqlEditor, 1);
        sqlInputInner->addWidget(sqlHistoryCombo);

        clearSqlBtn = new QPushButton(QStringLiteral("清空"));
        clearSqlBtn->setSizePolicy(QSizePolicy::Expanding, QSizePolicy::Expanding);
        clearSqlBtn->setCursor(Qt::PointingHandCursor);
        clearSqlBtn->setToolTip(QStringLiteral("清空输入框中的 SQL 语句"));

        formatSqlBtn = new QPushButton(QStringLiteral("换行整理"));
        formatSqlBtn->setSizePolicy(QSizePolicy::Expanding, QSizePolicy::Expanding);
        formatSqlBtn->setCursor(Qt::PointingHandCursor);
        formatSqlBtn->setToolTip(QStringLiteral("将 SQL 按关键词换行并整理空格，便于阅读"));

        queryBtn = new QPushButton(QStringLiteral("执行 SQL"));
        queryBtn->setSizePolicy(QSizePolicy::Expanding, QSizePolicy::Expanding);
        queryBtn->setCursor(Qt::PointingHandCursor);

        connect(clearSqlBtn, &QPushButton::clicked, this, [this]() {
            onClearSqlClicked();
        });

        connect(formatSqlBtn, &QPushButton::clicked, this, [this]() {
            onFormatSqlClicked();
        });

        connect(queryBtn, &QPushButton::clicked, this, [this]() {
            onQueryClicked();
        });

        QVBoxLayout *actionLayout = new QVBoxLayout;
        actionLayout->setSpacing(6);
        actionLayout->setContentsMargins(0, 0, 0, 0);
        actionLayout->addWidget(clearSqlBtn, 1);
        actionLayout->addWidget(formatSqlBtn, 1);
        actionLayout->addWidget(queryBtn, 1);

        QWidget *actionPanel = new QWidget;
        actionPanel->setFixedWidth(120);
        actionPanel->setFixedHeight(sqlAreaHeight);
        actionPanel->setLayout(actionLayout);

        inputLayout->addWidget(sqlInputFrame, 1, Qt::AlignTop);
        inputLayout->addWidget(actionPanel, 0, Qt::AlignTop);
        bottomLayout->addLayout(inputLayout, 2);

        QHBoxLayout *pageLayout = new QHBoxLayout;
        pageLayout->setSpacing(10);

        prevBtn = new QPushButton(QStringLiteral("上一页"));
        nextBtn = new QPushButton(QStringLiteral("下一页"));
        prevBtn->setFixedSize(88, 34);
        nextBtn->setFixedSize(88, 34);
        prevBtn->setCursor(Qt::PointingHandCursor);
        nextBtn->setCursor(Qt::PointingHandCursor);

        pageLabel = new QLabel(QStringLiteral("第 1 / 1 页"));

        pageJumpLabel = new QLabel(QStringLiteral("跳至"));
        pageJumpEdit = new QLineEdit;
        pageJumpEdit->setFixedWidth(56);
        pageJumpEdit->setFixedHeight(34);
        pageJumpEdit->setAlignment(Qt::AlignCenter);
        pageJumpEdit->setPlaceholderText(QStringLiteral("页"));
        pageJumpEdit->setValidator(new QIntValidator(1, 99999, pageJumpEdit));

        pageJumpBtn = new QPushButton(QStringLiteral("跳转"));
        pageJumpBtn->setFixedSize(68, 34);
        pageJumpBtn->setCursor(Qt::PointingHandCursor);

        exportBtn = new QPushButton(QStringLiteral("导出结果"));
        exportBtn->setFixedSize(96, 34);
        exportBtn->setCursor(Qt::PointingHandCursor);
        exportBtn->setToolTip(QStringLiteral("将当前查询结果导出为 CSV 表格（可用 Excel 打开）"));
        exportBtn->setEnabled(false);

        statusLabel = new QLabel(QStringLiteral("系统已就绪"));

        connect(prevBtn, &QPushButton::clicked, this, [this]() {
            onPrevPage();
        });
        connect(nextBtn, &QPushButton::clicked, this, [this]() {
            onNextPage();
        });
        connect(pageJumpBtn, &QPushButton::clicked, this, [this]() {
            onJumpToPage();
        });
        connect(pageJumpEdit, &QLineEdit::returnPressed, this, [this]() {
            onJumpToPage();
        });
        connect(exportBtn, &QPushButton::clicked, this, [this]() {
            onExportClicked();
        });

        pageLayout->addWidget(statusLabel);
        pageLayout->addStretch();
        pageLayout->addWidget(exportBtn);
        pageLayout->addWidget(prevBtn);
        pageLayout->addWidget(pageLabel);
        pageLayout->addWidget(pageJumpLabel);
        pageLayout->addWidget(pageJumpEdit);
        pageLayout->addWidget(pageJumpBtn);
        pageLayout->addWidget(nextBtn);

        bottomLayout->addLayout(pageLayout);

        mainVLayout->addWidget(bottomFrame);

        mainHLayout->addWidget(leftFrame);
        mainHLayout->addLayout(mainVLayout, 1);

        qApp->setFont(QFont("Microsoft YaHei UI", 9));
        applyTheme();
    }

    void uniformTableColumns()
    {
        if (!tableView || !model)
            return;

        const int cols = model->columnCount();
        if (cols <= 0)
            return;

        auto *header = tableView->horizontalHeader();
        for (int c = 0; c < cols; ++c)
        {
            header->setSectionResizeMode(c, QHeaderView::Stretch);
        }
    }

    void initHistoryComboHeader()
    {
        sqlHistoryCombo->blockSignals(true);
        sqlHistoryCombo->clear();
        sqlHistoryCombo->addItem(QStringLiteral("历史"));
        sqlHistoryCombo->setCurrentIndex(0);
        sqlHistoryCombo->blockSignals(false);
    }

    void setSqlText(const QString &sql)
    {
        sqlEditor->setPlainText(sql);
        QTextCursor cursor = sqlEditor->textCursor();
        cursor.movePosition(QTextCursor::Start);
        sqlEditor->setTextCursor(cursor);
        if (sqlEditor->verticalScrollBar())
            sqlEditor->verticalScrollBar()->setValue(0);
    }

    QString currentSqlText() const
    {
        return sqlEditor->toPlainText().trimmed();
    }

    void onClearSqlClicked()
    {
        setSqlText(QString());
        sqlEditor->setFocus();
        statusLabel->setText(QStringLiteral("输入框已清空"));
    }

    void onFormatSqlClicked()
    {
        const QString sql = currentSqlText();
        if (sql.isEmpty())
        {
            showError(QStringLiteral("输入错误"), QStringLiteral("请输入 SQL 语句后再整理"));
            return;
        }

        setSqlText(formatSqlForDisplay(sql));
        statusLabel->setText(QStringLiteral("SQL 已换行整理，结构更清晰"));
    }

    void loadHistory()
    {
        initHistoryComboHeader();

        QSettings settings("SCJDataSystem", "StudentDataSystem");
        const QStringList history = settings.value("sqlHistory").toStringList();

        for (const QString &sql : history)
        {
            if (!sql.trimmed().isEmpty())
            {
                sqlHistoryCombo->addItem(sql);
            }
        }
    }

    void saveHistory()
    {
        QSettings settings("SCJDataSystem", "StudentDataSystem");
        QStringList history;

        for (int i = 1; i < sqlHistoryCombo->count(); ++i)
        {
            const QString sql = sqlHistoryCombo->itemText(i).trimmed();
            if (!sql.isEmpty())
            {
                history << sql;
            }
        }

        settings.setValue("sqlHistory", history);
    }

    void addHistory(const QString &sql)
    {
        const QString s = sql.trimmed();
        if (s.isEmpty())
            return;

        for (int i = 1; i < sqlHistoryCombo->count(); ++i)
        {
            if (QString::compare(sqlHistoryCombo->itemText(i).trimmed(), s, Qt::CaseInsensitive) == 0)
            {
                sqlHistoryCombo->removeItem(i);
                break;
            }
        }

        sqlHistoryCombo->insertItem(1, s);

        while (sqlHistoryCombo->count() > maxHistory + 1)
        {
            sqlHistoryCombo->removeItem(sqlHistoryCombo->count() - 1);
        }

        sqlHistoryCombo->setCurrentIndex(0);
        saveHistory();
    }

    void copyToClipboard(const QString &text)
    {
        if (clipboard)
        {
            clipboard->setText(text);
        }
        statusLabel->setText(QStringLiteral("已复制到剪贴板"));
    }

    void showError(const QString &title, const QString &msg)
    {
        QMessageBox box(QMessageBox::Critical, title, msg, QMessageBox::Ok, this);
        box.setStyleSheet(R"(
            QMessageBox{
                background:#FFFFFF;
            }
            QMessageBox QLabel{
                color:#1E293B;
                font-size:14px;
            }
            QPushButton{
                background: qlineargradient(x1:0,y1:0,x2:1,y2:0, stop:0 #4F46E5, stop:1 #6366F1);
                color:white;
                border:none;
                border-radius:8px;
                min-width:80px;
                min-height:35px;
            }
            QPushButton:hover{
                background:#4338CA;
            }
        )");
        box.exec();
    }

    QString resolveDataPath(const QString &relativePath)
    {
        const QString overrideDir = qEnvironmentVariable("SCJ_DATA_DIR").trimmed();
        if (!overrideDir.isEmpty()) return QDir(overrideDir).absoluteFilePath(relativePath);
        const QStringList candidates = {
            QDir(QCoreApplication::applicationDirPath()).filePath("data/" + relativePath),
            QDir(QCoreApplication::applicationDirPath()).absoluteFilePath("../data/" + relativePath),
            QDir(QDir::currentPath()).filePath("data/" + relativePath),
            QDir(QDir::currentPath()).absoluteFilePath("../data/" + relativePath)};
        for (const QString &candidate : candidates)
            if (QFile::exists(candidate)) return candidate;
        return candidates.first();
    }

    bool loadTableData(const QString &tableName, TableData &out, QString &err)
    {
        if (!tableToFile().contains(tableName))
        {
            err = "表不存在：" + tableName;
            return false;
        }

        const QString path = resolveDataPath(tableToFile().value(tableName));
        QFile file(path);

        if (!file.exists())
        {
            err = "CSV 文件不存在：" + path;
            return false;
        }

        if (!file.open(QIODevice::ReadOnly))
        {
            err = "CSV 文件打开失败：" + path;
            return false;
        }

        const QByteArray data = file.readAll();
        file.close();

        const QString content = decodeBytes(data);

        QString parseErr;
        const QStringList lines = content.split(QRegularExpression("[\r\n]"), Qt::SkipEmptyParts);
        if (lines.isEmpty())
        {
            err = "CSV 文件为空：" + path;
            return false;
        }

        out.headers = splitCsvLine(lines.first(), parseErr);
        if (!parseErr.isEmpty())
        {
            err = "表头解析失败：" + parseErr;
            return false;
        }

        for (QString &h : out.headers)
        {
            h = h.trimmed();
        }

        if (out.headers.isEmpty())
        {
            err = "表头为空：" + path;
            return false;
        }

        out.rows.clear();

        for (int i = 1; i < lines.size(); ++i)
        {
            const QString line = lines[i].trimmed();
            if (line.isEmpty())
                continue;

            QString rowErr;
            QStringList row = splitCsvLine(line, rowErr);
            if (!rowErr.isEmpty())
            {
                err = QString("第 %1 行解析失败：%2").arg(i + 1).arg(rowErr);
                return false;
            }

            for (QString &cell : row)
            {
                cell = cell.trimmed();
            }

            if (row.size() != out.headers.size())
            {
                err = QString("第 %1 行列数错误：应为 %2 列，实际为 %3 列").arg(i + 1).arg(out.headers.size()).arg(row.size());
                return false;
            }
            out.rows << row;
        }

        if (!validateTableRows(tableName, out.headers, out.rows, err))
            return false;

        return true;
    }

    bool saveTableData(const QString &tableName, const QStringList &headers, const QList<QStringList> &rows, QString &err)
    {
        if (!tableToFile().contains(tableName))
        {
            err = "表不存在：" + tableName;
            return false;
        }

        const QString path = resolveDataPath(tableToFile().value(tableName));
        const QFileInfo fileInfo(path);
        if (!fileInfo.dir().exists())
        {
            err = "CSV 数据目录不存在：" + fileInfo.dir().absolutePath();
            return false;
        }
        if (!validateTableRows(tableName, headers, rows, err)) return false;
        QSaveFile file(path);
        if (!file.open(QIODevice::WriteOnly))
        {
            err = "CSV 文件写入失败：" + path + "（" + file.errorString() + "）";
            return false;
        }

        QByteArray out;
        out.append("\xEF\xBB\xBF");
        {
            QStringList escapedHeaders;
            for (const QString &h : headers)
            {
                escapedHeaders << csvEscape(h);
            }
            out.append(escapedHeaders.join(",").toUtf8());
            out.append("\n");
        }

        for (const QStringList &row : rows)
        {
            QStringList escaped;
            for (const QString &cell : row)
            {
                escaped << csvEscape(cell);
            }
            out.append(escaped.join(",").toUtf8());
            out.append("\n");
        }

        if (file.write(out) != out.size())
        {
            file.cancelWriting();
            err = "CSV 文件写入不完整：" + path;
            return false;
        }
        if (!file.commit())
        {
            err = "CSV 文件保存失败：" + path + "（" + file.errorString() + "）";
            return false;
        }
        return true;
    }

    bool validateSqlKeyword(const QString &sql, QString &err)
    {
        const QString s = normalizeSpaces(trimTrailingSemicolons(sql));
        if (s.isEmpty())
        {
            err = "SQL 不能为空";
            return false;
        }

        const QString firstWord = s.section(' ', 0, 0);
        const QString upper = firstWord.toUpper();

        static const QStringList supported = {"SELECT", "INSERT", "UPDATE", "DELETE"};
        if (supported.contains(upper))
            return true;

        QString typoErr;
        if (detectKeywordTypo(firstWord, typoErr))
        {
            err = typoErr;
            return false;
        }

        err = "不支持的关键词：" + firstWord + "，仅支持 SELECT / INSERT / UPDATE / DELETE";
        return false;
    }

    bool validateParsedSelect(const ParsedSelect &ps, QString &err)
    {
        QSet<QString> uniqueTables;
        for (const QString &tableName : ps.fromTables)
        {
            if (uniqueTables.contains(tableName))
            {
                err = "FROM 子句中表名重复：" + tableName;
                return false;
            }
            uniqueTables.insert(tableName);

            if (!tableToFile().contains(tableName))
            {
                err = "表不存在：" + tableName;
                return false;
            }
        }

        if (!ps.orderDir.isEmpty() &&
            QString::compare(ps.orderDir, "ASC", Qt::CaseInsensitive) != 0 &&
            QString::compare(ps.orderDir, "DESC", Qt::CaseInsensitive) != 0)
        {
            err = "ORDER BY 仅支持 ASC 或 DESC";
            return false;
        }

        if (ps.multiTable)
        {
            if (ps.whereClause.isEmpty())
            {
                err = "多表联查必须包含 WHERE 条件";
                return false;
            }

            RowContext ctx;
            ctx.tables = ps.fromTables;

            for (const QString &tableName : ps.fromTables)
            {
                TableData td;
                if (!loadTableData(tableName, td, err))
                    return false;

                QStringList emptyRow(td.headers.size(), QString());
                td.rows = {emptyRow};
                ctx.tableData.insert(tableName, td);
                ctx.rowIndex.insert(tableName, 0);
            }

            for (const QString &rawField : ps.selectFields)
            {
                FieldRef ref;
                if (!parseFieldRefToken(rawField, ref, err))
                    return false;

                if (!ref.qualified)
                {
                    err = "多表查询中字段必须写成 表名.字段名 的形式：" + rawField;
                    return false;
                }

                if (!ctx.tableData.contains(ref.table))
                {
                    err = "表不存在：" + ref.table;
                    return false;
                }

                const TableData &td = ctx.tableData.value(ref.table);
                if (headerIndex(td.headers, ref.field) < 0)
                {
                    err = "字段不存在：" + ref.table + "." + ref.field;
                    return false;
                }
            }

            if (!validateWhereExpression(ps.whereClause, ctx, err))
                return false;

            const QList<WhereAtom> atoms = parseWhereToAtoms(ps.whereClause, err);
            if (!err.isEmpty())
                return false;

            if (atoms.isEmpty())
            {
                err = "WHERE 条件不能为空";
                return false;
            }

            if (!ps.orderField.isEmpty())
            {
                const int orderCol = findOrderColumnIndex(ps.selectFields, ps.orderField, ps.orderTable, err);
                if (!err.isEmpty())
                    return false;

                if (orderCol < 0)
                {
                    err = "ORDER BY 字段必须出现在 SELECT 列表中";
                    return false;
                }
            }

            return true;
        }

        const QString tableName = ps.fromTables.first();
        TableData table;
        if (!loadTableData(tableName, table, err))
            return false;

        const QStringList &headers = table.headers;

        if (ps.selectFields.size() == 1 && ps.selectFields.first() == "*")
        {
            // ok
        }
        else
        {
            for (const QString &rawField : ps.selectFields)
            {
                FieldRef ref;
                if (!parseFieldRefToken(rawField, ref, err))
                    return false;

                if (ref.qualified && ref.table != tableName)
                {
                    err = "字段表名与 FROM 表名不一致：" + rawField;
                    return false;
                }

                if (headerIndex(headers, ref.field) < 0)
                {
                    err = "字段不存在：" + ref.field;
                    return false;
                }
            }
        }

        if (!ps.whereClause.isEmpty())
        {
            if (!validateWhereExpressionSingleTable(ps.whereClause, headers, err))
                return false;
        }

        if (!ps.orderField.isEmpty())
        {
            const QString orderTable = ps.orderTable.isEmpty() ? tableName : ps.orderTable;
            if (orderTable != tableName)
            {
                err = "ORDER BY 表名与 FROM 表名不一致";
                return false;
            }

            if (headerIndex(headers, ps.orderField) < 0)
            {
                err = "ORDER BY 字段不存在：" + ps.orderField;
                return false;
            }
        }

        return true;
    }

    bool validateSelectSql(const QString &s, QString &err)
    {
        ParsedSelect ps;
        if (!parseSelectStatement(s, ps, err))
            return false;

        return validateParsedSelect(ps, err);
    }

    bool validateInsertSql(const QString &s, QString &err)
    {
        static const QRegularExpression re(
            R"(^INSERT\s+INTO\s+([A-Za-z_][A-Za-z0-9_]*)\s+VALUES\s*\((.*)\)$)",
            QRegularExpression::CaseInsensitiveOption);

        const auto m = re.match(s);
        if (!m.hasMatch())
        {
            err = "INSERT 语法错误，应为：insert into 表名 values(...)";
            return false;
        }

        const QString tableName = m.captured(1).trimmed().toLower();
        const QString valuesText = m.captured(2).trimmed();

        if (!tableToFile().contains(tableName))
        {
            err = "表不存在：" + tableName;
            return false;
        }

        TableData table;
        if (!loadTableData(tableName, table, err))
            return false;

        QString splitErr;
        const QStringList rawValues = splitSqlListByComma(valuesText, splitErr);
        if (!splitErr.isEmpty())
        {
            err = "INSERT VALUES 解析失败：" + splitErr;
            return false;
        }

        if (rawValues.isEmpty())
        {
            err = "INSERT VALUES 不能为空";
            return false;
        }

        if (rawValues.size() != table.headers.size())
        {
            err = QString("VALUES 个数必须与表字段个数一致：表有 %1 列，你给了 %2 个值")
                      .arg(table.headers.size())
                      .arg(rawValues.size());
            return false;
        }

        for (const QString &token : rawValues)
        {
            QString valueErr;
            (void)parseSqlValueToken(token, valueErr);
            if (!valueErr.isEmpty())
            {
                err = valueErr;
                return false;
            }
        }

        return true;
    }

    bool validateUpdateSql(const QString &s, QString &err)
    {
        if (!s.contains(QRegularExpression(R"(\bWHERE\b)", QRegularExpression::CaseInsensitiveOption)))
        {
            err = "UPDATE 必须带 WHERE，防止全表更新";
            return false;
        }

        static const QRegularExpression re(
            R"(^UPDATE\s+([A-Za-z_][A-Za-z0-9_]*)\s+SET\s+(.+?)\s+WHERE\s+(.+)$)",
            QRegularExpression::CaseInsensitiveOption);

        const auto m = re.match(s);
        if (!m.hasMatch())
        {
            err = "UPDATE 语法错误，应为：update 表名 set 字段=值[,字段=值...] where 条件";
            return false;
        }

        const QString tableName = m.captured(1).trimmed().toLower();
        const QString setClause = m.captured(2).trimmed();
        const QString whereClause = m.captured(3).trimmed();

        if (setClause.isEmpty())
        {
            err = "SET 子句不能为空";
            return false;
        }

        if (whereClause.isEmpty())
        {
            err = "WHERE 条件不能为空";
            return false;
        }

        if (!tableToFile().contains(tableName))
        {
            err = "表不存在：" + tableName;
            return false;
        }

        TableData table;
        if (!loadTableData(tableName, table, err))
            return false;

        QString splitErr;
        const QStringList assignments = splitSqlListByComma(setClause, splitErr);
        if (!splitErr.isEmpty())
        {
            err = "SET 子句解析失败：" + splitErr;
            return false;
        }

        if (assignments.isEmpty())
        {
            err = "SET 子句不能为空";
            return false;
        }

        for (const QString &assign : assignments)
        {
            const int eq = findUnquotedChar(assign, '=');
            if (eq < 0)
            {
                err = "SET 子句格式错误：" + assign;
                return false;
            }

            const QString field = assign.left(eq).trimmed();
            const QString valueToken = assign.mid(eq + 1).trimmed();

            if (!isIdentifier(field))
            {
                err = "SET 字段语法错误：" + field;
                return false;
            }

            if (headerIndex(table.headers, field) < 0)
            {
                err = "字段不存在：" + field;
                return false;
            }

            QString valueErr;
            (void)parseSqlValueToken(valueToken, valueErr);
            if (!valueErr.isEmpty())
            {
                err = valueErr;
                return false;
            }
        }

        return validateWhereExpressionSingleTable(whereClause, table.headers, err);
    }

    bool validateDeleteSql(const QString &s, QString &err)
    {
        if (!s.contains(QRegularExpression(R"(\bWHERE\b)", QRegularExpression::CaseInsensitiveOption)))
        {
            err = "DELETE 必须带 WHERE，防止全表删除";
            return false;
        }

        static const QRegularExpression re(
            R"(^DELETE\s+FROM\s+([A-Za-z_][A-Za-z0-9_]*)\s+WHERE\s+(.+)$)",
            QRegularExpression::CaseInsensitiveOption);

        const auto m = re.match(s);
        if (!m.hasMatch())
        {
            err = "DELETE 语法错误，应为：delete from 表名 where 条件";
            return false;
        }

        const QString tableName = m.captured(1).trimmed().toLower();
        const QString whereClause = m.captured(2).trimmed();

        if (whereClause.isEmpty())
        {
            err = "WHERE 条件不能为空";
            return false;
        }

        if (!tableToFile().contains(tableName))
        {
            err = "表不存在：" + tableName;
            return false;
        }

        TableData table;
        if (!loadTableData(tableName, table, err))
            return false;

        return validateWhereExpressionSingleTable(whereClause, table.headers, err);
    }

    bool validateSqlSyntax(const QString &sql, QString &err)
    {
        if (!validateSqlKeyword(sql, err))
            return false;

        const QString s = normalizeSpaces(trimTrailingSemicolons(sql));

        if (!checkBalancedQuotes(s, err))
            return false;

        if (s.startsWith("SELECT", Qt::CaseInsensitive))
            return validateSelectSql(s, err);
        if (s.startsWith("INSERT", Qt::CaseInsensitive))
            return validateInsertSql(s, err);
        if (s.startsWith("UPDATE", Qt::CaseInsensitive))
            return validateUpdateSql(s, err);
        if (s.startsWith("DELETE", Qt::CaseInsensitive))
            return validateDeleteSql(s, err);

        err = "仅支持 SELECT / INSERT / UPDATE / DELETE";
        return false;
    }

    bool executeSQL(const QString &sql, QString &err)
    {
        if (!validateSqlSyntax(sql, err))
            return false;

        const QString s = normalizeSpaces(trimTrailingSemicolons(sql));

        if (s.startsWith("SELECT", Qt::CaseInsensitive))
            return executeSelect(s, err);
        if (s.startsWith("INSERT", Qt::CaseInsensitive))
            return executeInsert(s, err);
        if (s.startsWith("UPDATE", Qt::CaseInsensitive))
            return executeUpdate(s, err);
        if (s.startsWith("DELETE", Qt::CaseInsensitive))
            return executeDelete(s, err);

        err = "仅支持 SELECT / INSERT / UPDATE / DELETE";
        return false;
    }

    bool executeSelectSingleTable(const ParsedSelect &ps, QString &err)
    {
        const QString tableName = ps.fromTables.first();

        if (!tableToFile().contains(tableName))
        {
            err = "表不存在：" + tableName;
            return false;
        }

        TableData table;
        if (!loadTableData(tableName, table, err))
            return false;

        const QStringList &headers = table.headers;
        const QList<QStringList> &rows = table.rows;

        QList<int> selectedColumns;
        QStringList displayHeaders;

        if (ps.selectFields.size() == 1 && ps.selectFields.first() == "*")
        {
            for (int i = 0; i < headers.size(); ++i)
            {
                selectedColumns << i;
                displayHeaders << displayHeaderFor(headers[i]);
            }
        }
        else
        {
            for (const QString &rawField : ps.selectFields)
            {
                FieldRef ref;
                if (!parseFieldRefToken(rawField, ref, err))
                    return false;

                if (ref.qualified && ref.table != tableName)
                {
                    err = "字段表名与 FROM 表名不一致：" + rawField;
                    return false;
                }

                const int idx = headerIndex(headers, ref.field);
                if (idx < 0)
                {
                    err = "字段不存在：" + ref.field;
                    return false;
                }

                selectedColumns << idx;
                displayHeaders << displayHeaderFor(headers[idx]);
            }
        }

        if (!ps.whereClause.isEmpty())
        {
            if (!validateWhereExpressionSingleTable(ps.whereClause, headers, err))
                return false;
        }

        int orderIndex = -1;
        bool ascending = true;

        if (!ps.orderField.isEmpty())
        {
            const QString orderTable = ps.orderTable.isEmpty() ? tableName : ps.orderTable;
            if (orderTable != tableName)
            {
                err = "ORDER BY 表名与 FROM 表名不一致";
                return false;
            }

            orderIndex = headerIndex(headers, ps.orderField);
            if (orderIndex < 0)
            {
                err = "ORDER BY 字段不存在：" + ps.orderField;
                return false;
            }

            ascending = (QString::compare(ps.orderDir, "DESC", Qt::CaseInsensitive) != 0);
        }

        QList<QStringList> filteredRows;
        filteredRows.reserve(rows.size());

        for (const QStringList &row : rows)
        {
            if (ps.whereClause.isEmpty())
            {
                filteredRows << row;
            }
            else
            {
                QString whereErr;
                const bool ok = evaluateWhereExpressionSingleTable(ps.whereClause, headers, row, whereErr);
                if (!whereErr.isEmpty())
                {
                    err = whereErr;
                    return false;
                }
                if (ok)
                    filteredRows << row;
            }
        }

        if (orderIndex >= 0 && filteredRows.size() > 1)
        {
            std::sort(filteredRows.begin(), filteredRows.end(), [orderIndex, ascending](const QStringList &a, const QStringList &b) {
                const QString left = (orderIndex < a.size()) ? a[orderIndex].trimmed() : QString();
                const QString right = (orderIndex < b.size()) ? b[orderIndex].trimmed() : QString();

                bool ok1 = false;
                bool ok2 = false;
                const double d1 = left.toDouble(&ok1);
                const double d2 = right.toDouble(&ok2);

                int cmp = 0;
                if (ok1 && ok2)
                {
                    if (std::abs(d1 - d2) < 1e-12)
                        cmp = 0;
                    else if (d1 < d2)
                        cmp = -1;
                    else
                        cmp = 1;
                }
                else
                {
                    cmp = QString::compare(left, right, Qt::CaseInsensitive);
                }

                return ascending ? (cmp < 0) : (cmp > 0);
            });
        }

        currentHeaders = displayHeaders;
        currentRows.clear();

        for (const QStringList &row : filteredRows)
        {
            QStringList selectedRow;
            for (int idx : selectedColumns)
            {
                selectedRow << ((idx < row.size()) ? row[idx] : QString());
            }
            currentRows << selectedRow;
        }

        currentPage = 1;
        showPage();

        if (currentRows.isEmpty())
            statusLabel->setText(QStringLiteral("暂无数据"));
        else
            statusLabel->setText(QStringLiteral("查询成功，共 %1 条记录").arg(currentRows.size()));

        return true;
    }

    bool executeSelectMultiTable(const ParsedSelect &ps, QString &err)
    {
        RowContext ctx;
        ctx.tables = ps.fromTables;

        for (const QString &tableName : ps.fromTables)
        {
            if (!tableToFile().contains(tableName))
            {
                err = "表不存在：" + tableName;
                return false;
            }

            TableData td;
            if (!loadTableData(tableName, td, err))
                return false;

            ctx.tableData.insert(tableName, td);
            ctx.rowIndex.insert(tableName, 0);
        }

        QStringList displayHeaders;
        for (const QString &rawField : ps.selectFields)
        {
            FieldRef ref;
            if (!parseFieldRefToken(rawField, ref, err))
                return false;

            if (!ref.qualified)
            {
                err = "多表查询中字段必须写成 表名.字段名 的形式：" + rawField;
                return false;
            }

            if (!ctx.tableData.contains(ref.table))
            {
                err = "表不存在：" + ref.table;
                return false;
            }

            const TableData &td = ctx.tableData.value(ref.table);
            const int idx = headerIndex(td.headers, ref.field);
            if (idx < 0)
            {
                err = "字段不存在：" + ref.table + "." + ref.field;
                return false;
            }

            displayHeaders << (ref.table + "." + displayHeaderFor(td.headers.at(idx)));
        }

        if (!ps.whereClause.isEmpty())
        {
            if (!validateWhereExpression(ps.whereClause, ctx, err))
                return false;
        }

        QList<WhereAtom> atoms;
        if (!ps.whereClause.isEmpty())
        {
            atoms = parseWhereToAtoms(ps.whereClause, err);
            if (!err.isEmpty())
                return false;
        }

        QList<QStringList> resultRows;
        buildJoinRowsPruned(0, ctx, ps, atoms, resultRows, err);
        if (!err.isEmpty())
            return false;

        if (!ps.orderField.isEmpty())
        {
            const int orderCol = findOrderColumnIndex(ps.selectFields, ps.orderField, ps.orderTable, err);
            if (!err.isEmpty())
                return false;

            if (orderCol < 0)
            {
                err = "ORDER BY 字段必须出现在 SELECT 列表中";
                return false;
            }

            const bool ascending = (QString::compare(ps.orderDir, "DESC", Qt::CaseInsensitive) != 0);
            std::sort(resultRows.begin(), resultRows.end(), [orderCol, ascending](const QStringList &a, const QStringList &b) {
                const QString left = (orderCol < a.size()) ? a[orderCol].trimmed() : QString();
                const QString right = (orderCol < b.size()) ? b[orderCol].trimmed() : QString();

                bool ok1 = false;
                bool ok2 = false;
                const double d1 = left.toDouble(&ok1);
                const double d2 = right.toDouble(&ok2);

                int cmp = 0;
                if (ok1 && ok2)
                {
                    if (std::abs(d1 - d2) < 1e-12)
                        cmp = 0;
                    else if (d1 < d2)
                        cmp = -1;
                    else
                        cmp = 1;
                }
                else
                {
                    cmp = QString::compare(left, right, Qt::CaseInsensitive);
                }

                return ascending ? (cmp < 0) : (cmp > 0);
            });
        }

        currentHeaders = displayHeaders;
        currentRows = resultRows;
        currentPage = 1;
        showPage();

        if (currentRows.isEmpty())
            statusLabel->setText(QStringLiteral("暂无数据"));
        else
            statusLabel->setText(QStringLiteral("查询成功，共 %1 条记录").arg(currentRows.size()));

        return true;
    }

    bool executeSelect(const QString &sql, QString &err)
    {
        ParsedSelect ps;
        if (!parseSelectStatement(sql, ps, err))
            return false;

        for (const QString &tableName : ps.fromTables)
        {
            if (!tableToFile().contains(tableName))
            {
                err = "表不存在：" + tableName;
                return false;
            }
        }

        if (ps.multiTable)
            return executeSelectMultiTable(ps, err);

        return executeSelectSingleTable(ps, err);
    }

    bool executeInsert(const QString &sql, QString &err)
    {
        static const QRegularExpression re(
            R"(^INSERT\s+INTO\s+([A-Za-z_][A-Za-z0-9_]*)\s+VALUES\s*\((.*)\)$)",
            QRegularExpression::CaseInsensitiveOption);

        const auto m = re.match(sql);
        if (!m.hasMatch())
        {
            err = "INSERT 语法错误，应为：insert into 表名 values(...)";
            return false;
        }

        const QString tableName = m.captured(1).trimmed().toLower();
        const QString valuesText = m.captured(2).trimmed();

        if (!tableToFile().contains(tableName))
        {
            err = "表不存在：" + tableName;
            return false;
        }

        TableData table;
        if (!loadTableData(tableName, table, err))
            return false;

        QString splitErr;
        const QStringList rawValues = splitSqlListByComma(valuesText, splitErr);
        if (!splitErr.isEmpty())
        {
            err = "INSERT VALUES 解析失败：" + splitErr;
            return false;
        }

        if (rawValues.size() != table.headers.size())
        {
            err = QString("VALUES 个数必须与表字段个数一致：表有 %1 列，你给了 %2 个值")
                      .arg(table.headers.size())
                      .arg(rawValues.size());
            return false;
        }

        QStringList newRow;
        for (const QString &token : rawValues)
        {
            QString valueErr;
            const QString value = parseSqlValueToken(token, valueErr);
            if (!valueErr.isEmpty())
            {
                err = valueErr;
                return false;
            }
            newRow << value;
        }

        table.rows << newRow;

        if (!saveTableData(tableName, table.headers, table.rows, err))
            return false;

        loadCSVData(tableName);
        statusLabel->setText(QStringLiteral("插入成功，已新增 1 条记录"));
        return true;
    }

    bool executeDelete(const QString &sql, QString &err)
    {
        if (!sql.contains(QRegularExpression(R"(\bWHERE\b)", QRegularExpression::CaseInsensitiveOption)))
        {
            err = "DELETE 必须带 WHERE，防止全表删除";
            return false;
        }

        static const QRegularExpression re(
            R"(^DELETE\s+FROM\s+([A-Za-z_][A-Za-z0-9_]*)\s+WHERE\s+(.+)$)",
            QRegularExpression::CaseInsensitiveOption);

        const auto m = re.match(sql);
        if (!m.hasMatch())
        {
            err = "DELETE 语法错误，应为：delete from 表名 where 条件";
            return false;
        }

        const QString tableName = m.captured(1).trimmed().toLower();
        const QString whereClause = m.captured(2).trimmed();

        if (!tableToFile().contains(tableName))
        {
            err = "表不存在：" + tableName;
            return false;
        }

        TableData table;
        if (!loadTableData(tableName, table, err))
            return false;

        if (!validateWhereExpressionSingleTable(whereClause, table.headers, err))
            return false;

        QList<QStringList> keptRows;
        int deletedCount = 0;

        for (const QStringList &row : table.rows)
        {
            QString whereErr;
            const bool match = evaluateWhereExpressionSingleTable(whereClause, table.headers, row, whereErr);
            if (!whereErr.isEmpty())
            {
                err = whereErr;
                return false;
            }

            if (match)
                ++deletedCount;
            else
                keptRows << row;
        }

        table.rows = keptRows;

        if (!saveTableData(tableName, table.headers, table.rows, err))
            return false;

        loadCSVData(tableName);
        statusLabel->setText(QStringLiteral("删除成功，影响 %1 条记录").arg(deletedCount));
        return true;
    }

    bool executeUpdate(const QString &sql, QString &err)
    {
        if (!sql.contains(QRegularExpression(R"(\bWHERE\b)", QRegularExpression::CaseInsensitiveOption)))
        {
            err = "UPDATE 必须带 WHERE，防止全表更新";
            return false;
        }

        static const QRegularExpression re(
            R"(^UPDATE\s+([A-Za-z_][A-Za-z0-9_]*)\s+SET\s+(.+?)\s+WHERE\s+(.+)$)",
            QRegularExpression::CaseInsensitiveOption);

        const auto m = re.match(sql);
        if (!m.hasMatch())
        {
            err = "UPDATE 语法错误，应为：update 表名 set 字段=值[,字段=值...] where 条件";
            return false;
        }

        const QString tableName = m.captured(1).trimmed().toLower();
        const QString setClause = m.captured(2).trimmed();
        const QString whereClause = m.captured(3).trimmed();

        if (!tableToFile().contains(tableName))
        {
            err = "表不存在：" + tableName;
            return false;
        }

        TableData table;
        if (!loadTableData(tableName, table, err))
            return false;

        if (!validateWhereExpressionSingleTable(whereClause, table.headers, err))
            return false;

        QString splitErr;
        const QStringList assignments = splitSqlListByComma(setClause, splitErr);
        if (!splitErr.isEmpty())
        {
            err = "SET 子句解析失败：" + splitErr;
            return false;
        }

        QMap<int, QString> updates;

        for (const QString &assign : assignments)
        {
            const int eq = findUnquotedChar(assign, '=');
            if (eq < 0)
            {
                err = "SET 子句格式错误：" + assign;
                return false;
            }

            const QString field = assign.left(eq).trimmed();
            const QString valueToken = assign.mid(eq + 1).trimmed();

            if (!isIdentifier(field))
            {
                err = "SET 字段语法错误：" + field;
                return false;
            }

            const int idx = headerIndex(table.headers, field);
            if (idx < 0)
            {
                err = "字段不存在：" + field;
                return false;
            }

            QString valueErr;
            const QString value = parseSqlValueToken(valueToken, valueErr);
            if (!valueErr.isEmpty())
            {
                err = valueErr;
                return false;
            }

            updates[idx] = value;
        }

        int updatedCount = 0;

        for (QStringList &row : table.rows)
        {
            QString whereErr;
            const bool match = evaluateWhereExpressionSingleTable(whereClause, table.headers, row, whereErr);
            if (!whereErr.isEmpty())
            {
                err = whereErr;
                return false;
            }

            if (match)
            {
                for (auto it = updates.begin(); it != updates.end(); ++it)
                {
                    const int idx = it.key();
                    if (idx >= 0 && idx < row.size())
                    {
                        row[idx] = it.value();
                    }
                }
                ++updatedCount;
            }
        }

        if (!saveTableData(tableName, table.headers, table.rows, err))
            return false;

        loadCSVData(tableName);
        statusLabel->setText(QStringLiteral("更新成功，影响 %1 条记录").arg(updatedCount));
        return true;
    }

    void loadCSVData(const QString &tableName)
    {
        QString err;
        if (!executeSelect(QString("SELECT * FROM %1").arg(tableName), err))
        {
            showError(QStringLiteral("启动错误"), err);
        }
    }

    void showPage()
    {
        model->clear();
        model->setColumnCount(currentHeaders.size());
        model->setHorizontalHeaderLabels(currentHeaders);

        const int start = (currentPage - 1) * pageSize;
        const int end = std::min(start + pageSize, static_cast<int>(currentRows.size()));

        for (int i = start; i < end; ++i)
        {
            QList<QStandardItem *> items;

            for (const QString &cell : currentRows[i])
            {
                auto *item = new QStandardItem(cell);
                item->setTextAlignment(Qt::AlignCenter);
                item->setToolTip(cell);

                bool ok = false;
                const int score = cell.toInt(&ok);
                if (ok)
                {
                    if (score < 60)
                        item->setForeground(QColor("#EF4444"));
                    else if (score >= 90)
                        item->setForeground(QColor("#10B981"));
                }

                items << item;
            }

            model->appendRow(items);
        }

        const int totalPages = totalPageCount();
        pageLabel->setText(QStringLiteral("第 %1 / %2 页").arg(currentPage).arg(totalPages));

        prevBtn->setEnabled(currentPage > 1);
        nextBtn->setEnabled(currentPage < totalPages);

        uniformTableColumns();

        if (exportBtn)
            exportBtn->setEnabled(!currentRows.isEmpty());
    }

    bool exportResultsToCsv(const QString &path, QString &err) const
    {
        QFile file(path);
        if (!file.open(QIODevice::WriteOnly | QIODevice::Truncate))
        {
            err = QStringLiteral("无法写入文件：") + path;
            return false;
        }

        QByteArray out;
        out.append("\xEF\xBB\xBF");

        QStringList escapedHeaders;
        for (const QString &h : currentHeaders)
            escapedHeaders << csvEscape(h);
        out.append(escapedHeaders.join(",").toUtf8());
        out.append("\n");

        for (const QStringList &row : currentRows)
        {
            QStringList escaped;
            for (const QString &cell : row)
                escaped << csvEscape(cell);
            out.append(escaped.join(",").toUtf8());
            out.append("\n");
        }

        if (file.write(out) != out.size())
        {
            file.close();
            err = QStringLiteral("文件写入不完整：") + path;
            return false;
        }

        file.close();
        return true;
    }

    void onExportClicked()
    {
        if (currentRows.isEmpty() || currentHeaders.isEmpty())
        {
            showError(QStringLiteral("导出失败"), QStringLiteral("当前没有可导出的查询结果，请先执行 SELECT 查询"));
            return;
        }

        const QString defaultName = QStringLiteral("query_result_%1.csv")
                                        .arg(QDateTime::currentDateTime().toString("yyyyMMdd_HHmmss"));

        QString path = QFileDialog::getSaveFileName(
            this,
            QStringLiteral("导出查询结果"),
            QDir::homePath() + "/" + defaultName,
            QStringLiteral("CSV 表格 (*.csv)"));

        if (path.isEmpty())
            return;

        if (!path.endsWith(".csv", Qt::CaseInsensitive))
            path += ".csv";

        QString err;
        if (!exportResultsToCsv(path, err))
        {
            showError(QStringLiteral("导出失败"), err);
            return;
        }

        statusLabel->setText(
            QStringLiteral("已导出 %1 条记录到 %2").arg(currentRows.size()).arg(QDir::toNativeSeparators(path)));
    }

    void onQueryClicked()
    {
        const QString sql = currentSqlText();

        if (sql.isEmpty())
        {
            showError(QStringLiteral("输入错误"), QStringLiteral("请输入 SQL 语句"));
            return;
        }

        queryBtn->setText(QStringLiteral("执行中..."));
        queryBtn->setEnabled(false);
        statusLabel->setText(QStringLiteral("正在执行 SQL ..."));

        QTimer::singleShot(80, this, [this, sql]() {
            QString err;
            const bool ok = executeSQL(sql, err);

            queryBtn->setText(QStringLiteral("执行 SQL"));
            queryBtn->setEnabled(true);

            if (!ok)
            {
                statusLabel->setText(QStringLiteral("执行失败"));
                showError(QStringLiteral("SQL 错误"), err);
                return;
            }

            addHistory(sql);
        });
    }

    void onJumpToPage()
    {
        const int totalPages = totalPageCount();
        const QString text = pageJumpEdit->text().trimmed();
        if (text.isEmpty())
        {
            showError(QStringLiteral("输入错误"), QStringLiteral("请输入要跳转的页码"));
            return;
        }

        bool ok = false;
        const int page = text.toInt(&ok);
        if (!ok || page < 1 || page > totalPages)
        {
            showError(QStringLiteral("输入错误"),
                      QStringLiteral("页码无效，请输入 1 到 %1 之间的整数").arg(totalPages));
            return;
        }

        currentPage = page;
        pageJumpEdit->clear();
        showPage();
        statusLabel->setText(QStringLiteral("已跳转到第 %1 页").arg(currentPage));
    }

    void onPrevPage()
    {
        if (currentPage > 1)
        {
            --currentPage;
            showPage();
        }
    }

    void onNextPage()
    {
        const int totalPages = totalPageCount();
        if (currentPage < totalPages)
        {
            ++currentPage;
            showPage();
        }
    }
};

int main(int argc, char *argv[])
{
    QApplication app(argc, argv);
    QCoreApplication::setOrganizationName("SCJDataSystem");
    QCoreApplication::setApplicationName("StudentDataSystem");
    app.setStyle("Fusion");

    QFont font("Microsoft YaHei UI", 10);
    app.setFont(font);

    DataQuerySystem window;
    if (QCoreApplication::arguments().contains("--check-data"))
        return window.checkDataFiles();
    if (QCoreApplication::arguments().contains("--self-test"))
        return window.runSelfTest();

    window.show();

    return app.exec();
}

/*
 * =============================================================================
 * SQL 语言样例参考（注释，不参与编译执行）
 * =============================================================================
 *
 * 【一、单表查询】
 * -- 查询全部列
 * select * from tab_student;
 *
 * -- 查询指定列（大小写不敏感，空格数量不影响）
 * select id, name, clazz_id from tab_student;
 * SELECT ID , NAME from tab_class;
 *
 * -- 带条件查询
 * select id,name from tab_student where clazz_id='101';
 * select * from tab_student where name like '%孙%';
 * select * from tab_score where result >= 90;
 *
 * -- 组合条件
 * select id,name from tab_student where clazz_id='101' and name like '%黄%';
 *
 * -- 排序
 * select id,name from tab_student order by id desc;
 *
 *
 * 【二、双表联查】
 * -- 班级名称 + 学生姓名（101班）
 * select tab_class.name, tab_student.name
 * from tab_class, tab_student
 * where tab_class.id = tab_student.clazz_id and tab_class.id = '101';
 *
 * -- 学生姓名 + 成绩
  select tab_student.name, tab_score.result
  from tab_student, tab_score
  where tab_score.stu_id = tab_student.id and tab_student.id = '2024184127';

 * -- 102班学生名单
 * select tab_class.name, tab_student.name, tab_student.id
 * from tab_class, tab_student
 * where tab_class.id = '102' and tab_student.clazz_id = tab_class.id;
 *
 *
 * 【三、三表联查】
 * -- 101班数据结构成绩
 * select tab_student.name, tab_course.name, tab_score.result
 * from tab_student, tab_course, tab_score
 * where tab_student.clazz_id = '101'
 *   and tab_score.stu_id = tab_student.id
 *   and tab_score.course_id = tab_course.id
 *   and tab_course.name = '数据结构';
 *
 * -- 指定学生各科成绩
 * select tab_student.name, tab_course.name, tab_score.result
 * from tab_student, tab_course, tab_score
 * where tab_student.id = '2025754102'
 *   and tab_score.stu_id = tab_student.id
 *   and tab_score.course_id = tab_course.id;
 *
 *
 * 【四、四表联查】
 * -- 101班 C语言程序设计 成绩（课设标准示例）
 * select tab_class.name, tab_student.name, tab_course.name, tab_score.result
 * from tab_class, tab_student, tab_course, tab_score
 * where tab_class.id = '101'
 *   and tab_course.name = 'C语言程序设计'
 *   and tab_student.clazz_id = tab_class.id
 *   and tab_score.stu_id = tab_student.id
 *   and tab_score.course_id = tab_course.id;
 *
 * -- 102班高等数学成绩
 * select tab_class.name, tab_student.name, tab_course.name, tab_score.result
 * from tab_class, tab_student, tab_course, tab_score
 * where tab_class.id = '102'
 *   and tab_course.name = '高等数学'
 *   and tab_student.clazz_id = tab_class.id
 *   and tab_score.stu_id = tab_student.id
 *   and tab_score.course_id = tab_course.id;
 *
 * -- 101班不及格记录
 * select tab_class.name, tab_student.name, tab_course.name, tab_score.result
 * from tab_class, tab_student, tab_course, tab_score
 * where tab_class.id = '101'
 *   and tab_student.clazz_id = tab_class.id
 *   and tab_score.stu_id = tab_student.id
 *   and tab_score.course_id = tab_course.id
 *   and tab_score.result < 60;
 *
 *
 * 【五、数据修改】
 * -- 更新（必须带 WHERE，在原数据上修改）
 * update tab_student set name='陈诗梵（演示）' where id='2025754102';
 *
 * -- 删除（必须带 WHERE）
 * delete from tab_score where stu_id='2025754103' and course_id='1106';
 *
 * -- 插入（VALUES 个数必须与表列数一致）
 * insert into tab_student values('8888888888','课设测试','暂无','101');
 *
 *
 * 【六、典型错误样例（语法检查应拦截）】
 * selct * from tab_student;                          -- 关键词拼写错误
 * select id,name from tb;                            -- 表不存在
 * select id,name, from tab_class;                    -- 字段列表多余逗号
 * select id,na from tab_class;                       -- 字段名写错
 * select id name from tab_student;                   -- 字段间缺少逗号
 * select age from tab_student;                       -- 字段不存在
 * select id,name from tab_student where sex=男;      -- 中文值未加引号
 * select * from tab_student where name='张三;         -- 引号未闭合
 * select * from tab_student where name=张 三;          -- 值含空格未加引号
 * select *,name from tab_student;                    -- 不能混用 *
 * update tab_student set name='张三';                -- UPDATE 缺少 WHERE
 * delete from tab_score;                               -- DELETE 缺少 WHERE
 * insert into tab_student values('1','张三','男');    -- VALUES 个数不匹配
 * select * from tab_score where result >=;            -- 比较运算符后缺值
 *
 * =============================================================================
 */
