# CriticalLayers 1.0.0　复验说明

[返回总览](README.md) · [机读结果](records/results.json) · [基线复验](records/baseline/results.json) · [定理索引](THEOREMS.md) · [回归方法](tests/README.md)

**状态为已完成双重放与公理审计。** 新库和只导入它的复核文件都分别通过 `leanchecker --fresh` 和 `leanchecker-paranoid --fresh`。新包的 14 个步骤全部退出 0，首次运行前根目录和基线均没有 `.lake`。本次新包验证用时 404.281 秒，部分检查并行，不能把每行秒数相加当作总用时。脚本保存了每步的命令、退出码和原始输出。

## 1　版本和交付边界

| 项目 | 本次采用的值 |
|---|---|
| 新库 | CriticalLayers 1.0.0，源码指纹 `7289a479b8ae86e5f3cbfcf71be5d259c2f1a048465b109eaebe7b4370045406` |
| 本地路径依赖 | RoundedGeometry Research 2.3.0，源码指纹 `1f21615719a319d6b63924112ff5a48355fcecb218202179f0f02752d1636e4c` |
| 工具 | Lean 4.37.0，发行提交 `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`，Windows x86-64，Python 3.12.14 |
| 证明库 | 109 个实现模块加 1 个公开入口，合计 110 个模块，11,643 行源码 |
| 手写声明 | 782 条定理、390 个定义、22 个缩写和 28 个结构，合计 1,222 项 |
| 编译环境 | 定义模块属于新库的 3,622 个常量，含 1,723 个内部项。1,899 个非内部项逐个打印公理 |
| 复核文件 | 29 个新增定义或定理，全部单独打印公理。196 项完整声明打印，24 组有序片段核查 |

原始依赖的 `SHA256SUMS` 有 362 条文件记录。拷贝后另行执行它自己的 `python -B verify.py --proofs`，268 个原项目模块、887 个原具名审计项，构建、两次重放和公理审计均通过，耗时 315.205 秒。见[本次基线结果](records/baseline/results.json)。基线包本身原有的[发布结果](Baseline/records/results.json)和这次重验分开保存。原基线的 `--proofs` 不重跑原包的有限实验。

新版本的 [release.json](release.json) 记录 136 个参与源码指纹的文件。计算方式为原依赖的源码指纹加换行，再按相对路径排序，逐项写入文件 SHA-256、两个空格、相对路径和换行，最后对 UTF-8 字节取 SHA-256。证明库、入口、审核文件、测试程序、命令行程序、示例 CSV 和构建描述在内。说明文档、发布清单和保存的日志由根目录 [SHA256SUMS](SHA256SUMS) 另外逐个覆盖。该清单不包含自己。散列用于识别文件变动，未作第三方签名。

## 2　怎么重做

在一个新目录解压，进入 `CriticalLayers`。确保 Lean 4.37.0 发行版的可执行目录在 `PATH` 中，也可以在运行 Python 时通过 `LEAN_BIN` 指向这个目录。需要 Python 3.10+，不要使用 `-O`。基线是路径依赖，无需网络数学库。若用工具链管理器，需事先备好锁定版本。

```text
python -B verify.py --integrity
python -B verify.py
```

第一条复算文件指纹、源码清单、模块可达性、已存公理集合和验证统计，不调用 Lean。第二条先完成同样的核查，再执行全部构建与回归。只复查证明可用 `python -B verify.py --proofs`。要减少并行进程可加 `--serial`。脚本将新日志写在 `rerun/`，它与本地生成的 `.lake/` 等缓存不属于发布文件。若目录已有构建缓存，脚本会报告 `clean_build: false`。请用新的解压目录获得与本次相同的空缓存起点。

复验脚本的关键 Lean 命令如下。复核文件单独输出对象，再以它为目标重放，避免只检查主入口而漏掉重新表述的命题。

```text
lake build CriticalLayers
lake env leanchecker -v --fresh CriticalLayers
lake env leanchecker-paranoid -v --fresh CriticalLayers
lake env lean tests/Inventory.lean
lake env lean Audit.lean
lake env lean Review.lean
lake env lean -o .lake/build/lib/lean/Review.olean Review.lean
lake env leanchecker -v --fresh Review
lake env leanchecker-paranoid -v --fresh Review
```

## 3　逐步结果

| 步骤 | 退出码 | 秒 | 原始输出 |
|---|---:|---:|---|
| 公开入口构建 | 0 | 105.914 | [build.log](records/build.log) |
| 公开入口标准重放 | 0 | 88.439 | [fresh.log](records/fresh.log) |
| 公开入口严格重放 | 0 | 104.430 | [paranoid.log](records/paranoid.log) |
| 新模块全量枚举 | 0 | 1.940 | [inventory.log](records/inventory.log) |
| 逐项公理打印 | 0 | 1.315 | [audit.log](records/audit.log) |
| 复核文件与完整打印 | 0 | 3.740 | [review.log](records/review.log) |
| 生成复核文件对象 | 0 | 3.786 | [review_object.log](records/review_object.log) |
| 从 Lean 导出物理字表 | 0 | 2.489 | [fixtures.tsv](records/fixtures.tsv) |
| 网格、反例和路径回归 | 0 | 105.414 | [regression.log](records/regression.log) |
| 通用整数编解码 | 0 | 62.528 | [codec.log](records/codec.log) |
| 固定高度表与几何 | 0 | 6.202 | [profiles.log](records/profiles.log) |
| 符号坐标与六维等距 | 0 | 9.089 | [orthants.log](records/orthants.log) |
| 复核文件标准重放 | 0 | 84.026 | [review_fresh.log](records/review_fresh.log) |
| 复核文件严格重放 | 0 | 99.600 | [review_paranoid.log](records/review_paranoid.log) |

**检查器的关系。** 两个检查器都来自上述 Lean 4.37.0 发行版。两个 `--fresh` 运行均执行了实际重放。没有把它们称为两个相互独立开发的定理证明系统。构建日志里的 Lake 任务数包含依赖和构建任务，项目模块数按可达源码模块和编译环境逐一核对。

## 4　公理、公开入口和复核

1. [CriticalLayers.lean](CriticalLayers.lean) 只通过显式导入联通新库。`verify.py` 从入口遍历依赖，要求每个实现模块都可达，外部直接导入限于本地基线。对证明源码、[Audit.lean](Audit.lean) 和 [Review.lean](Review.lean) 扫描占位证明、另设公理和绕过常规检查的求值入口。
2. [Inventory.lean](tests/Inventory.lean) 是只读检查脚本。它按**定义所在模块**枚举常量，包含命名空间不在 `CriticalLayers` 下的辅助项。对内部和非内部常量都读取公理依赖，并把源码行号与定义名写入[清单](records/inventory.log)。所有手写声明按文件、行号、名称和类型逐一匹配。检查脚本使用 Lean 的元编程接口，证明库不引用该脚本。
3. [公理打印](records/audit.log)和环境枚举的非内部常量集合完全相等。允许的依赖仅为 `propext`、`Classical.choice`、`Quot.sound` 的子集。1,899 个打印项中有 578 项无公理依赖。非内部项包括构造器、投影、等式定理等自动声明。782 这个数只计新库的手写定理。按声明查看依赖见[全部声明](DECLARATIONS.md)。
4. 复核文件仅 `import CriticalLayers`。它展开开闭立方体、路径连续性、两次舍入和输出秩，重述 A、B、必经接触、单针条件、全半径消息数、给定高度表和同步等距。普通编译与输出对象时的[完整打印](records/review.log)逐字一致。脚本从输出读取全部打印项及 29 份公理报告，对 24 个重要声明检查真实打印内容和量词次序。片段匹配用于防止遗漏关键条件，数学证明由内核核查。
5. 对 `Readback.direction_A` 核对先选一族映射再量化半径和点。对 `Readback.direction_B` 核对全族先固定盒、针和场，再任取划分和标号对。对 `Readback.synchronized` 核对同一对合适用于每个模式、所有半径，分量数在选择端点表之前给出。复核文件通过独立编译和重放，但其中的推论允许调用主库。另一路不依赖定量形变的分量论证见 [Independent](CriticalLayers/Independent.lean)。

## 5　结论等级与有限核算

| 对象 | 等级 | 范围 |
|---|---|---|
| A1–A5、B1–B10、盒内对照 | 已完成双重放与公理审计 | 精确范围以 [Review.lean](Review.lean)、[主库索引](THEOREMS.md)和正文给出的参数条件为准 |
| 所有半径的最少消息、求解器数值表、固定高度表判定、计数和混合进位 | 已完成双重放与公理审计 | 含空谱、零点单例和两种查询模式 |
| 给定高度表后的同场实现和无标号等距实现 | 已完成双重放与公理审计 | 一般轴向网格。没有要求每个高度表都来自 binary32 程序 |
| 命令行文件解析、输出和异常处理 | Lean 已编译，另有有限核算 | 核心计数、编号、反编号和有理报告往返属于已重放的库定理 |
| 小规模对照、舍入样本、故意改错和格点统计 | 有限核算 | 脚本没有充当连续性、存在性或任意规模结论的证明前提 |
| $G(k,d)$ 的二项式求和写法和对数记法 | 纸面推导 | 库中证明的是等势、递推、计数乘积及以 $2^k$ 表示的最小性 |

[物理回归](records/tests/summary.json)有 48 个程序、900 个字、6,146 扇门，三轨各取 13 个半径，合计 1,872 次。折叠回计覆盖 328,004,983,364 个中心积胞腔，实际计算 5,321,024 个缓存真值模式。另有 1,050 次纵轴展开核对、125,280 项形变取样、5 个故意错误和 6 个取等对照。[单步日志](records/tests/grid.jsonl)与[反例坐标、输入及输出秩](records/tests/counterexamples.json)随包提供。

[通用编号](records/tests/codec.json)核对 278 个划分及 14,946 张完整表。[给定高度表的穷举](records/tests/adaptive.json)检查 769 张候选表，110 张合格，遍历 81,839 种对称标记安排，逐集比对 2,598 个完整编号和 465 个非对角编号。独立三维计算覆盖 91 个集合、546 个半径实例和 2,184 个查询。[符号坐标回归](records/tests/orthants.json)在 13 个六维实例上核对 89 个等距对应，显式处理 194,832 个安全胞腔。算法和折叠依据见[测试说明](tests/README.md)。

交付的日志保存于 `records/`。解压后再次完整运行时，脚本会重新导出物理字表，并对字表和 13 份确定性回归文件逐一作字节比较。耗时、工作路径、平台信息等运行环境数据不用于判定数学结果是否相同。
