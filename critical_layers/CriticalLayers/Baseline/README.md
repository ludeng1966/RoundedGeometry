# RoundedGeometry 2.3 · 统一 Lean 理论库

本包是两篇论文的共同源码和研究拓展。理论入口为 `import RoundedGeometry`，含 268 个项目证明模块和 887 项具名定理审计。共享源版本为 `1f21615719a319d6b63924112ff5a48355fcecb218202179f0f02752d1636e4c`。

## 半径 1 的承诺问题

[数学证明](proof/PROOF.zh.md)、[原字表](proof/WIRING.zh.md)、[编码和空间分析](proof/ENCODING.zh.md)、[承诺识别](proof/PROMISE.zh.md)、[定理对应](ENDPOINT.md)和 [Lean 顶层入口](Unified/PromiseComplexity.lean)覆盖本次研究拓展。新增的证明和坐标数据只在本研究版及其专题导出包中出现。独立专题包不需要论文、外部 Lean 库或原项目目录。导出到一个新位置可执行

    python -B export.py --paper Endpoint --out ../endpoint

## 复验

使用 Lean 4.37.0、随附的本机编译工具链、lake、leanchecker、leanchecker-paranoid 以及 Python 3.10 或更高版本。无外部 Lean 包和 Python 包依赖。解压到较短的可写路径，Windows 双击 `verify.cmd`，Unix 可运行 `sh verify.sh`。也可以在根目录执行

    python -B verify.py

若 Lean 工具不在 PATH，令 LEAN_BIN 指向工具链的 bin 目录。两个启动脚本可通过 RG_PYTHON 选择 Python。默认构建所有目标，同时执行两个检查器的完整 `--fresh` 重放。公理审计和原有回归在第三组进程中依次执行。低内存环境可加 `--serial`，只复验证明可加 `--proofs`，只核对文件和依赖清单可加 `--integrity`。清洁构建请从新解压目录开始。

[定理与边界](THEOREMS.md)按问题组织。全部声明见 [Audit.lean](Audit.lean)，只允许 propext、Classical.choice、Quot.sound 的子集。两个检查器来自同一 Lean 工具链，均重放整个理论入口的依赖闭包。六个控制台适配器另行编译。编译器、硬件、文件读写和 Python 测试不在数学证明内。

[原始复验记录](records/results.json)保存在 records/，每次复验写入 rerun/。SHA256SUMS 排除其自身和 .lake、rerun、__pycache__ 这三类本地生成目录。根目录的 release.json 给出入口、模块清单和共享版本。

## 导出两篇独立投稿包

在本包根目录给出一个新的外部目标位置。可省略 `--paper` 以同时导出两包。

    python -B export.py --out ../derived
    python -B export.py --paper FMSD --out ../first
    python -B export.py --paper TCS --out ../second

脚本跟踪每个根模块和对应控制台程序的本地 import 依赖，逐字节复制源文件，生成各自的 Lake 配置、公理清单、说明与 ZIP。版本标识覆盖共同库所有证明和控制台源码，包内的 SHA256SUMS 独立校验实际交付内容。独立包无需访问本库、另一篇论文、基线版本或原工作目录。

如果后续修改了证明，请在研究版副本中同步维护根模块、Audit.lean 中的分组和 release/ 中的定理表模板。下列维护命令从工作副本的当前依赖图导出两篇，各自重新构建并重放全部检查，成功后才生成压缩包。它不覆盖旧版，也不沿用旧验证记录。

    python -B export.py --recheck --out ../updated

## 提速对照的复测

本次版本沿用 2.0 已有的五组回归，不使用新增演示。以往的计时报告保存在冻结的 2.0 研究包中。若需用当前版本重跑对照，请先分别完成两个版本的 `lake build`，再从本包根目录执行

    python -B benchmark.py --before ../RoundedGeometry_v1 --repeats 3 --suites words rounding reference specialized certificates --output rerun/benchmark.json

常规复验无需旧版。参考程序的执行时间和堆占用不是复杂性定理的证明依据。
