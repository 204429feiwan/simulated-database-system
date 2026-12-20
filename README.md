# Simulated Database System

Qt/C++ 学生信息管理程序，使用 CSV 作为本地持久化存储。

## 功能

- 学生信息 CRUD、查询与主键约束
- 输入验证与异常提示
- CSV 读取/保存，使用 QSaveFile 原子保存
- 数据目录相对定位；可用 `SCJ_DATA_DIR` 覆盖数据目录进行测试

## 环境与构建

Windows、Qt 6.x、MinGW GCC、CMake，以及 CLion 或 Qt Creator。请根据本机 Qt、MinGW 与 CMake 安装位置配置 IDE Toolchain。

使用 CMake 配置后构建目标 `SCJDataSystem01` 并运行。默认从应用目录或工作目录附近定位 `data`。

## 已验证

数据加载、CRUD、查询、CSV 保存/重载和非法输入处理已完成验证。