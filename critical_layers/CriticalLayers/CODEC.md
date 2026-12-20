# 用 Lean 还原求解器端点

[总览](README.md) · [数学原理](ALL_RADII.md) · [命令行入口](Codec.lean) · [实际输出](records/tests/demo.txt) · [按高度表计算](PROFILE.md) · [两针对照](CASES.md)

本页命令的当前目录是解压后的 `CriticalLayers` 根目录。使用 Lean 4.37.0，首次运行先构建公开库。无需安装额外的数学库或 Python 包。

```text
lake build CriticalLayers
lake env lean --run Codec.lean demo
```

## 1　先跑真实程序的五针例子

`demo` 会调用基线的实际求解器计算 25 个报告。输入是二维 binary32 程序，锚轴位于 $-67108896+[-3,3]$，横轴位于 $50331648+[8,16]$，只有一个字、一扇 High 门。用局部坐标表示，安全区域恰为 $[-3,3]\times(10,16]$。五根针的锚位移取零，横位移依次取 $10,11,13,14,16$。

| 记法 | 报告的含义 |
|---|---|
| `.` | 没有可行半径，返回 `none` |
| `0+` | 只在零半径成功 |
| `1-` | $[0,1)$ |
| `2+` | $[0,2]$ |
| `5/2-` | $[0,5/2)$，按有理数精确读取 |
| `_` | 只查不同标号时省略的对角项，仅用于输出 |

完整输入是[报告表](examples/reports.csv)。第 0 根针位于被排除的下端，整行为空。第 4 根针位于保留的上端，它到其余安全针的报告是 `0+`。这两类报告在[数值高度表](examples/heights.csv)中都显示为零。

```text
.,.,.,.,.
.,1-,1-,1-,0+
.,1-,3-,2+,0+
.,1-,2+,2+,0+
.,0+,0+,0+,0+
```

计算得到划分的最小标号表 `[0,1,2,2,1]`，编号 44。只恢复不同标号时最坏需要 6 位，当前发送 `101100`。完整查询再发送 5 位 `11000`，从右向左，第 0 位对应第 0 根针。于是完整编号是 $44\cdot32+24=1432$，11 位写作 `10110011000`。

## 2　把编码、传输和解码分开

```text
lake env lean --run Codec.lean encode examples/reports.csv
lake env lean --run Codec.lean decode examples/heights.csv 1432
lake env lean --run Codec.lean off examples/heights.csv 44
lake env lean --run Codec.lean cost 100
```

* `encode` 输入完整报告方阵，给出高度表、消息的十进制编号和定长二进制写法。逐项核对通用与固定高度两套编码的完整和异针读法。`PASS round trip` 表示四组都成功。
* `decode` 输入高度方阵与十进制完整编号，输出完整报告。它不读取原报告表。
* `off` 输入同一高度方阵与非对角编号，对角线用 `_` 占位。
* `cost` 使用整数动态规划计算 Bell 数和两种最小位数，不枚举所有划分。`cost 100` 的两个位数是 385、485。

## 3　指定高度表，直接算最短编号

若收发两端已经约定高度表，可以跳过通用编号中和这张表不相容的号码。下面的命令先查看事件，再分别恢复含自身和只查不同标号的答案。

```text
lake env lean --run Codec.lean inspect examples/heights.csv
lake env lean --run Codec.lean local examples/heights.csv 131
lake env lean --run Codec.lean local-off examples/heights.csv 13
```

| 模式 | 示例的十进制编号 | 最小定长位数 | 解码命令 |
|---|---:|---:|---|
| 通用，含对角 | 1432 | 11 | `decode` |
| 通用，异针 | 44 | 6 | `off` |
| 按此高度表，含对角 | 131 | 8 | `local` |
| 按此高度表，异针 | 13 | 5 | `local-off` |

`inspect` 第一行给出只依据针数的通用界，最后一行给出本表的精确消息数和位数。中间每行是一个事件，依次为半径、弱类最小代表、严格类代表列表、可以退出的代表、异针选择数、完整选择数。具体值见[输出原文](records/tests/events.txt)。完整模式共 $2\cdot3\cdot3\cdot10=180$ 种选择，异针模式共 $1\cdot2\cdot2\cdot5=20$ 种选择。完整编号 0 到 179 全部可用，异针编号 0 到 19 全部可用。命令行输入十进制整数，显示的 `ε` 代表零位消息，解码时传 0。

`encode` 同时列出 `off`、`full`、`local_off`、`local_full`。输出中的 `bits` 是定长位串本身。解码时必须选对编号方式和原高度表。一个范围内的编号在另一种方式下可能对应完全不同的表。

## 4　三针的跨层合并

```text
lake env lean --run Codec.lean encode examples/nested.csv
lake env lean --run Codec.lean decode examples/nested-heights.csv 23
lake env lean --run Codec.lean off examples/nested-heights.csv 2
```

[这个小表](examples/nested.csv)专门检验两个不同的非对角高度。它是合成的谱表，不依赖物理程序运行。划分编号为 2，标号表为 `[0,1,0]`。三根针的自查询端点都能取到，完整编号为 $2\cdot8+7=23$。在半径 1 处三针连通。半径到 2 时，0 和 1 恰好失去连通性。合并严格类代表的原因见[三针反例](ALL_RADII.md)。

这张表下的 `local_off` 是 1，`local_full` 是 2。可以用 `lake env lean --run Codec.lean local examples/nested-heights.csv 2` 还原。固定高度后，四种非对角选择乘上八种对角状态，恰好有 32 张完整表。

## 5　自备方阵

输入文件为无表头的 UTF-8 纯文本，一行一行写方阵，用英文逗号分隔。支持非负整数和分数，分母必须为正。避免带引号、空字段、小数、科学计数法或前缀符号。报告方阵的每个高度后必须紧跟 `+` 或 `-`，空谱单独写 `.`。空谱不可写成 `0-`。高度矩阵只写数值，包括对角线。

工具检查方阵形状、对称性和路径拼接蕴含的传递性。解码还检查编号范围与规范性。例如三针高度表上，非对角编号 3 虽小于 $B_3=5$，却不是这张表可产生的规范编号，会被拒绝。编码端还会以实际往返结果检查输入。

**保证的范围。** 对已解析的有理表，`Profile.check` 在 Lean 中证明等价于可实现性，任何通过者在一般有界轴向网格中有实现。是否可以由某个特定格式或一套给定的门实现，需要进一步条件。通用往返见 [OptimalCodec](CriticalLayers/OptimalCodec.lean) 和 [ProfileCheck](CriticalLayers/ProfileCheck.lean)。给定高度表后的精确位数、双向往返与所有编号可用见 [AdaptiveCorrect](CriticalLayers/AdaptiveCorrect.lean) 和 [AdaptiveTheorem](CriticalLayers/AdaptiveTheorem.lean)。这些算法以报表或数值高度为输入，解码器不需要原程序。命令行解析、显示和错误提示通过运行测试核对。

[通用编码的测试记录](records/tests/codec.json)列出 278 个划分编号、14,946 张双事件公式表、16 针压力样例和 11 项拒绝测试。双事件批量测试按已证报告公式构造，五针演示独立运行真正的求解器。[给定高度表的测试记录](records/tests/adaptive.json)将局部编号与直接穷举的解集逐项比对。
