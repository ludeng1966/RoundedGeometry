# 原字表的生成规则与连通接口

这份附记给出[主证明第 2 节](PROOF.zh.md)中用到的原字表 $W$。以下量均在缩放前取值。所列规则按集合解释。需要逐位一致的次序和重复项时，以 [GenerateWords](../../../RoundedGuards/GenerateWords.lean) 的 `draft` 和 `rules f false` 为准。

## 1　如何用删去一个浮点输出来读取一个布尔值

沿用 $P,D_j,f,h,H,Z_r$，置
\[
 t_j=8(n+2-j),\qquad A_j=-3D_j/2+D_jh,\qquad
 \beta_T(k)={\bf1}\{\operatorname{dist}(k,T\mathbb Z)<T/4\}.
\]
$[a,b]@r$ 表示横向输出区间 $[a,b]$ 与竖向输出单点 $[Z_r,Z_r]$ 的一对测试。要求 $\beta_T=1$ 时在横区间删掉 $-T+1/2+Th/2$，要求 $\beta_T=0$ 时删掉 $-T+1/2$。删点时以被删秩的前驱、后继为新端点发出非空闭区间，对第二个测试继续做同样处理。所有测试尺度都是不小于 32 的二的幂。

在活动层 $k\equiv2\pmod4$，横向输入在 $-T-1/2$ 附近间距为 $Th$，输出在 $-T+1/2$ 附近间距为 $Th/2$。以 $h$ 为单位，输出 $-T+1/2$ 的原像条件是 $k$ 距 $T\mathbb Z$ 小于 $T/4$，输出 $-T+1/2+Th/2$ 的原像条件是 $k$ 距 $T/2+T\mathbb Z$ 小于 $T/4$。等号因 $4\mid T/4$ 而不发生。两条件恰有一个成立，相应原像只有一个输入秩。故测试满足时不留缺口，测试失败时缺去一个完整输入秩。下述用法都把被删秩放在两端连接区的严格内部。该结论在 [Reader](../../../RoundedGuards/Reader.lean)、[Horizontal](../../../RoundedGuards/Horizontal.lean) 和 [DecodeWords](../../../RoundedGuards/DecodeWords.lean) 中落实为实际秩的等式与不等式。

## 2　站带和量词

对每个 $0\le j\le n$，在横向单点 $A_j$ 放低站与高站，竖向输出依次为 $[Z_0,Z_{t_{j+1}}]$ 和 $[Z_{H-t_{j+1}},Z_H]$。若 $j\ge1$ 且 $Q_j=\forall$，还放中站 $[Z_{t_j},Z_{H-t_j}]$。不填根列。

对每个 $1\le j\le n$，横向连接行均使用 $[A_j,A_{j-1}]$ 且要求 $\beta_{D_j/4}=0$。下表列出其余条件。

| $Q_j$ | 行号 | 额外要求 | 连接的父站与子站 |
|---|---|---|---|
| $\exists$ | $0$ | 无 | 低与低 |
| $\exists$ | $H$ | 无 | 高与高 |
| $\forall$ | $0$ | $\beta_{D_j}=1$ | 低与低 |
| $\forall$ | $H-t_j$ | $\beta_{D_j}=1$ | 中与高 |
| $\forall$ | $t_j$ | $\beta_{D_j}=0$ | 中与低 |
| $\forall$ | $H$ | $\beta_{D_j}=0$ | 高与高 |

横向单点 $A_j$ 是奇秩。在 $|k-aD_j|<D_j/2$ 的整块内，一个固定的输入值 $A_j-1-aD_jh$ 恰好通过。块边界平局时该站消失。原盒中根列的唯一块以 $P$ 为中心，左端层 $k=P/2$ 只有参考横秩，没有根站。这也是临界投影需要放大带的原因。

写 $d'=D_{j-1}$。父块内通过筛选的活动层分布在相对父中心偏移 $\pm d',\pm3d'$ 的四个子块中。内侧两块读到 1，外侧两块读到 0。每个子块都包含活动层，并完全包含于父块。偶编号子块不会形成跨过父块边界的通路。因此存在量词并联两种取值，全称量词用中站把两种取值串联。

## 3　子句、填隔行与回路

令
\[
 F=[-2P,-7P/4],\quad N=[A_0,-20],\quad R=[-8,-7],\quad
 r_c=-8-8c,\qquad r_*=-8m-6 .
\]

1. 子句 $c$ 的三条文字行依次为 $[-2P,-20]@(r_c-2i)$，$0\le i<3$。正文字 $x_j$ 要求 $\beta_{D_j}=1$，负文字要求 0。第 4 行 $[-2P,-20]@(r_c-6)$ 要求 $\beta_{P/4}=1$，在根下所有被选中的叶块中均断开。
2. 在 $r_c-1,r_c-3,r_c-5$ 分别放 $F$ 与 $N$。若 $c+1<m$，在 $r_c-7$ 只放一个区间，偶数 $c$ 取 $F$，奇数 $c$ 取 $N$。
3. 在 $-7$ 到 $0$ 的每个整数行放 $N$。在 $r_*+1$ 到 $H-1$ 的每个整数行放 $R$。在 $r_*,H$ 两行各放 $[A_0,-7]$。这些都是竖向单点测试。

负高度的同一子句有四条并行横行。端部仅有规定的转向，子句依次串接。由于 $m$ 为偶数，贯通时从近端进入并从近端退出。回路与文字行之间有正间隔，底部盖行从 $A_0$ 才开始，无法填上文字的删点。活动层之间的非活动层只保留站带。因而同一叶块的重复矩阵只能经站互通，各活动层处在同一组祖先取值下。

## 4　用到的是整个图的定理

上面给出生成方法和读法。主证明实际调用 [RankReduction](../../../RoundedGuards/RankReduction.lean) 的 `rank_truth`，它对两个方向都成立。上界方向允许所有坐标秩差至多 1 的接触。下界方向只需面接触。全局定理的推导包含 [NoShortcuts](../../../RoundedGuards/NoShortcuts.lean) 对断片的分离、[PostContacts](../../../RoundedGuards/PostContacts.lean) 对站点接触的分类、[ActiveBlocks](../../../RoundedGuards/ActiveBlocks.lean) 对层级作用域的检查和 [RootProbes](../../../RoundedGuards/RootProbes.lean) 对根端点的读出。它不要求删去未选择的块，也不把失败行的两半当作空集。

在[主证明](PROOF.zh.md)中，原图定理只用于原占用秩集。新加的三字会改变整个点集。对临界安全路径，先用 [PromiseProjection](../../../Unified/PromiseProjection.lean) 排除竖通道，再用 [PromiseGraph](../../../Unified/PromiseGraph.lean) 把放大横带上的走步送回原图，最后才应用原图定理。正向的闭半径路径需另用 [LiveTransport](../../../Unified/LiveTransport.lean) 和 [PromiseTransfer](../../../Unified/PromiseTransfer.lean)。
