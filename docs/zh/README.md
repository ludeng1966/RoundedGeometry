# RoundedGeometry 2.4 · 统一 Lean 4 形式化理论库

本仓库是两篇舍入几何论文与半径 1 承诺可达性研究拓展的统一 Lean 4 源码库。理论入口为 `import RoundedGeometry`，包含 **297** 个项目证明模块、**7** 个控制台适配器与 **1,269** 项无自定义公理的具名定理审计（仅允许 `propext`、`Classical.choice`、`Quot.sound` 的子集）。

共享源版本（覆盖全部证明模块与 CLI 适配器）：`b52c9d392483a9ff384d5ecefa34a3129778a6c7a3a8dc76df9357a8e3840085`。

## 仓库目录结构

```text
.
├── RoundedGeometry.lean      # 统一理论总入口（汇聚 RN32Proof / RoundedGuards / Unified）
├── RN32Proof.lean            # FMSD 论文证明入口
├── Unified.lean              # 统一语义与拓展证明入口
├── Audit.lean                # 1,269 项具名定理的公理审计入口
├── lakefile.lean             # Lake 4.37.0 构建配置（含 5 个库与 7 个可执行目标）
├── lean-toolchain            # 锁定 leanprover/lean4:v4.37.0
├── lake-manifest.json        # 无外部依赖清单
├── release.json              # 模块清单、可执行程序映射与共享源版本
├── SHA256SUMS                # 全部仓库源码与测试夹具的 SHA-256 校验表
├── GeometryCore/             # 共享最大范数、连续路径、折线与闭立方体侵蚀核心
├── RN32Proof/                # FMSD 论文证明模块（余量证书、限值连通、刚体失败与求解器）
├── RoundedGuards/            # TCS 论文证明模块（含 RoundedGuards.lean 及 86 个子模块）
├── Unified/                  # 统一浮点语义、滤波持久性与承诺端点复杂度证明模块
├── cli/                      # 7 个 Lean 控制台可执行程序入口
│   ├── Main.lean             # rn32_dag_checker
│   ├── MarginMain.lean       # rn32_margin_checker
│   ├── CoupledMain.lean      # rn32_fiber_checker
│   ├── ReferenceMain.lean    # rn32_reference
│   ├── EmitMain.lean         # guard_words
│   ├── RowsMain.lean         # row_words
│   └── RoundedMain.lean      # rounded_reference
├── critical_layers/          # FMSD 临界层编码库（CriticalLayers 1.0.0）与 SceneCheck 验证器
├── tcs_tm_extension/         # TCS 多带图灵机与相位压缩写出器扩展（285 个证明模块）
├── artifacts/                # FMSD 与 TCS 实验补充材料复现数据、驱动与校验脚本
├── bridge/                   # 跨论文 13 项共享定理（Unified.CrossPaper）独立重放脚本
├── docs/                     # 多语言导航与扩展归档说明
├── proof/                    # 半径 1 承诺问题的数学证明与编码说明（中文）
├── tests/                    # Python 回归测试驱动与夹具（含 tests/data/）
├── release/                  # 分篇导出包 README / 定理表模板
├── verify.py / .cmd / .sh    # 完整性校验、构建、双检查器重放与回归测试入口
├── export.py                 # 从统一库导出 FMSD / TCS / Endpoint 独立源码包
├── benchmark.py              # 五组回归对照计时脚本
├── LICENSE                   # 仓库顶层 Apache 2.0 许可证
├── LICENSE-FMSD              # FMSD 独立导出包 Apache 2.0 许可证
└── LICENSE-TCS               # TCS 独立导出包 Apache 2.0 许可证
```

## 定理导航与研究拓展

- **总览与统一接口**：[THEOREMS.md](THEOREMS.md)
- **FMSD 论文定理表**：[FMSD_THEOREMS.md](../../FMSD_THEOREMS.md)
- **TCS 论文定理表**：[TCS_THEOREMS.md](../../TCS_THEOREMS.md)
- **半径 1 承诺问题专题**：[定理对应与边界](ENDPOINT.md)、[数学证明](proof/PROOF.zh.md)、[原字表](proof/WIRING.zh.md)、[编码和空间分析](proof/ENCODING.zh.md)、[承诺识别](proof/PROMISE.zh.md)与 [Lean 顶层入口](../../Unified/PromiseComplexity.lean)

独立导出半径 1 承诺专题包可执行：

```sh
python -B export.py --paper Endpoint --out ../endpoint
```

## 复验

环境要求：Lean **4.37.0**（含随附本机编译工具链、`lake`、`leanchecker`、`leanchecker-paranoid`）及 **Python 3.10+**。无外部 Lean 包或第三方 Python 包依赖。

在仓库根目录执行：

```sh
python -B verify.py
```

Windows 也可双击 `verify.cmd`，Unix 可运行 `sh verify.sh`。若 Lean 工具链不在 `PATH`，请设置环境变量 `LEAN_BIN` 指向其 `bin` 目录；启动脚本可通过 `RG_PYTHON` 指定 Python 解释器。

- `--integrity`：仅校验 `SHA256SUMS` 文件哈希与模块依赖闭包；
- `--proofs`：只构建并重放证明与公理审计，跳过原生命令行回归；
- `--serial`：在低内存环境下串行执行两个内核重放与全部测试。

默认运行会构建全部库与 7 个可执行程序，执行 `leanchecker --fresh` 与 `leanchecker-paranoid --fresh` 双重内核重放，再运行 `Audit.lean` 公理审计及全部原生回归测试；日志与汇总结果输出至 `rerun/`（含 `rerun/results.json`），该目录已由 `.gitignore` 与 `SHA256SUMS` 排除。编译器、硬件、文件读写与 Python 测试驱动不在 Lean 数学证明范围内。

## 导出独立投稿包

在仓库根目录指定一个新的外部输出目录，可省略 `--paper` 同时导出 FMSD 与 TCS 两包：

```sh
python -B export.py --out ../derived
python -B export.py --paper FMSD --out ../first
python -B export.py --paper TCS --out ../second
```

脚本沿每个根模块与对应控制台程序的本地 `import` 依赖闭包逐字节复制源文件，自动生成各自的 `lakefile.lean`、`Audit.lean`、说明文档、`SHA256SUMS` 与压缩包。若在修改源码后的工作副本中希望重新构建并全量复验后再打包，可运行：

```sh
python -B export.py --recheck --out ../updated
```

## 提速对照复测

如需对比两个版本在五组既有回归上的耗时，请在两个版本均完成 `lake build` 后执行：

```sh
python -B benchmark.py --before ../RoundedGeometry_v1 --repeats 3 --suites words rounding reference specialized certificates --output rerun/benchmark.json
```

常规复验无需旧版仓库。参考程序的执行时间和堆占用不构成复杂性定理的证明依据。

## 许可证

本仓库采用 [Apache License 2.0](../../LICENSE)。分篇独立导出包同步提供 [LICENSE-FMSD](../../LICENSE-FMSD) 与 [LICENSE-TCS](../../LICENSE-TCS)（均为 Apache License 2.0）；`tests/data/` 中第三方上游测试数据的归属与许可保持原状，详见 [tests/data/PDAL-LICENSE.txt](../../tests/data/PDAL-LICENSE.txt)。
