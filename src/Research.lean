module

public import Research.Boundary
public import Research.Countdown
public import Research.Separation
public import Research.Word
public import Research.Drift
public import Research.OneMemory
public import Research.CounterBound
public import Research.Affine
public import Research.NativeAffine
public import Monodromy.Structure
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# 几何结构与可判定性：候选筛选报告

2026-11-10。当前主问题是实际返回的伸缩、同余守卫和组合结构。
已证明原生首次事件的几何正常形与双反馈充分判据。当前正权素数
预算和proper字符已推出整个返回观测轨道的有限覆盖，再得到原生
停机判定；原单倍率情形统一包含在内。同一四根几何的双卷绕家族
直接实现N/B倍率的首次截面返回。两方向尺度检查之外既有可判定
倍增程序，也有严格不可判定的两素数实例。
完整结构分界及原创性仍待确立。Theorem IV 尚未建立。

工作范围是当前五个有向原生回路及其逆、有限解析根选路、
完成路径词后的离散返回与原有停机语义。两个记忆坐标实际参与反馈的程序
是优先对象。本文档是研究记录；候选和手算构造均不充当已形式化定理。
现有 `Monodromy` 源码与论文保持原样；研究构建入口为 `lake build Research`。

## 已有证据与问题起点

`NativeWords.normalForm_eval` 已证明每个固定词 W 的作用为

    T_W(x,y,m) = (x+a_W, y+b_W, m+c_W+f_W(x)+g_W(y)),

其中 f_W、g_W 有限支撑。`execute_normalForm` 将该等式直接对应到真实
连续路径提升；`normalForm_eq_iff` 给出返回作用的唯一标准形式。
`normalForm_profiles_outside` 和 `normalForm_shift_bound` 以词长同时约束
探针支撑及下层位移。这些是固定词的结论，不是任意选路程序的整体标准形。

对程序行 q，原有路由读取 q=m mod d，再执行 W_q。跨时间的选路会耦合两
个记忆；“每个词没有混合项 f(x,y)”不能排除通用性：既有通用编译器的词
也满足这一标准形，见 `Structure.continuation_characterization`。

`normalForm` 保留为 noncomputable 的证明表达；分析算法使用原有可计算
`Word.evalInt`。`controlOffset_eq`、`leftRead_eq`、`rightRead_eq` 已核验
系数提取：R=length(W)+1；在 (R,R,0) 取得 c_W，在 (x,R,0)、(R,y,0)
的上层结果减去 c_W，取得 f_W(x)、g_W(y)。`leftSupport_eq`、
`rightSupport_eq` 已核验有限区间枚举恰好给出实际支撑。

已有有限观察、统一漂移及单计数器投影/高度界保留为工具。有限支撑不意味
有限重访：`Oscillation.native_two_returns`、`probe_repeats` 已给出反例。
`Countdown.no_finite_closed_observation` 与 `label_halting_primrec` 说明
全局有限停止商也不是停机可判定的必要条件。
`Research.OneMemory` 给出精确投影与有效的候选界；`Research.CounterOrbit`、
`Research.CounterBound` 给出独立的泵引理及高度/搜索界。原生单通道停机
判定的最后衔接尚未完成；本文件导入这些工具以统一审计其依赖。

## 候选一：循环 deck 位移的秩

令 Λ=Z² 为两个下层对数覆盖的 deck 平移格。先用每行的条件绕数值构造
有限根图：非停止根 q 到 q' 有边，当且仅当存在整数 x,y，使原生 W_q
把控制余数 q 送到 q'。最大词长为 L 时，每坐标枚举 [-L,L] 与一个远点
L+1 就涵盖所有分支值。这是逐边的局部可实现性，不是全局可达性预言机。

在每个强连通分量 C 中，取有向闭路下层净位移生成的子群 H_C ≤ Λ。
候选 A：若每个 H_C 的秩至多一，则整个程序的停机可判定。

理由：有限控制偏移有望把分量内的轨道写成 p+s_q+t*v；两侧探针沿该
格线拉回后只有有限异常点，或成为依赖 p 的固定参数。多个分量沿有限
有向无环图连接。这里需要完整证明进入、退出和发散，不能只证明格线公式。
两个坐标仍可被读取并往返；并未删去任一条件门。

检验重点：原始“所有行位移的秩”会被强制中间阶段的细分改变；循环位移
应吸收这种变化，但保持性尚未证明。GL₂(Z) 换基须同时运输探针超平面。
局部可行边可能拼出全局不可行闭路，造成过强的充分条件；不得把图上秩二
解释为实际独立反馈，更不得据此推出通用性。任意 rank 二程序可判定性仍
未被该猜想分类，反向断言需另找归约或反例。

已有理论定位：这是降维/单计数器方法的几何候选，不是新的一计数器理论。
循环效应维数已出现在 Zheng 的 VASS geometric dimension 研究，以及
Czerwiński 等对 SCC dimension 的研究 [1,2]。它们不允许任意零测试，
所以并非直接证明本猜想；本候选的新意也不能仅靠更换术语成立。
Flat counter systems [3] 是应首先恢复的经典基线，而非独立原创结果。

## 候选二：条件绕数余循环的平凡性

写 h_q(z)=c_q+f_q(x)+g_q(y)、v_q=(a_q,b_q)。自然但危险的猜想 B 是：
若存在共同势 H，使 h_q(z)=H(z+v_q)-H(z)，或所有 T_q 两两交换，
则停机可判定。它在同步共轭作用与观察时有清楚的几何含义。

独立手算已得到反例构造路线；尚未 Lean 形式化，不能当作已建立的反定理。
对任意 N≥1 状态双计数器机，令 D=4N，X,Y∈N，0≤s<N，

    F(x)=Σ_{0≤j<N} [x=4j],  J(x,y)=F(x)+2[y=0],  H(x,y)=x+J(x,y),
    ι(X,Y,s)=(D*X+4s, Y, H(D*X+4s,Y)).

则 q=m mod D=4s+[X=0]+2[Y=0]。有限根同时读取源状态及两个零位。
由固定源表及 q 确定常量 ΔX、ΔY、s'，令 v=(D*ΔX+4(s'-s),ΔY)，执行原生词

    W_q = S_J⁻¹ ; A_L^{v₁} ; A_R^{v₂} ; C^{v₁} ; S_J,

其中 S_J 用平移共轭零条件回路加入有限绕数 J。它的返回作用正是
T_q(z,m)=(z+v,m+H(z+v)-H(z))；全族共轭于平移，因此两两交换。
对合法非负计数器配置，代入即可检验一步模拟与停机根的一致性。
停机位定义为源指令在状态 floor(q/4) 停机。
源后继只用于正确性证明，运行时执行的是有限词表及既有根选路。

这一路线若形式化成立，将否定 B，而不是创造新的计算原语。它使用显式、
有效、依赖源机器的配置编码；尚未证明它满足 `NativeInterface` 的统一
数值输入输出，不能冒充该固定接口下的新通用性定理。

关键是：换成 m'=m-H 后，原观察变成 (m'+H(x,y)) mod D，两个零测试
仍然存在。只消去余循环而把观察偷偷改成 m' mod D，会改变计算系统。
H 含无界线性项；有界共同势的更窄条件仍未解决。上层标签本身有界也
不是可靠判据：已有 `CounterContinuation.label_eq` 及其三阶段模拟在合法
返回点只使用有限地址/阶段标签，却模拟任意双计数器机；完整模拟依据为
`CounterContinuation.two_returns`、`eval_encode`、`halting_iff`。
候选 B 因此降为反例核验任务，不作为正向可判定性判据继续推进。

## 候选三：探针首次返回的横向伸缩

这是优先问题。逐配置首次事件分析器、全参数有限符号表和事件迭代的停机
保真已通过 Lean；非扩张闭路的充分判据见下文。取非停止行实际支撑的并
A=⋃ supp(f_q)、B=⋃ supp(g_q)，以 E={x∈A 或 y∈B} 为事件集。
它是净条件绕数对初始返回分支的支撑线，包含词内平移的拉回；取消探针
已消去，不随词中加入取消对而改变。有限条整数
直线可拆为有限内核及无界射线；射线保留一个整数参数 u，并附有限根 q。
它们只是分析截面，不增加机器状态；本阶段重点是 A、B 均非空的情形。
实例须展示两侧在可达执行中确实改变根选路，单凭支撑非空还不足以确认。

E 外所有条件贡献为零；q 按固定有限表演化，在有限瞬态后周期运行，下层
位置沿周期净位移线性变化。尝试由这些真实轨道有效求出下一次进入 E、
停止或永不返回的完整结果，并用有限区间/同余类描述参数条件。在每个
无界分片上，候选返回式为 u' = a_e*u+b_e，其中 a_e,b_e 为有理数。
执行先检查当前停机位；对非停止输入，下一事件取最小 n≥1，使第 n 次
实际词返回停止或进入 E。同刻到达时保留原有停机语义，不作零长度返回。

必须首先证明该描述确实可从有限路径数据构造，覆盖所有输入和不返回轨道；
离散轨道越过探针线而未命中时不能按连续碰撞处理；excursion 内的停止也
必须与命中时刻比较。不能把“求首次返回”本身当作免费原语。
无界源且 a_e=0 的重置像、有限定义域分片的有限像，均须加入显式有限点集。
这些边不赋倍率；有限定义域不具有唯一斜率，不能赋予人为斜率。

已核验的逐配置算法在 `Research.Return`：`Returns.nextEvent` 只用有限
根循环搜索、整除、有限候选的最小值及已知次数的迭代。`nextEvent_sound`
证明成功结果是原词轨道的首个正事件；已停机输入按原约定返回时间零。
`nextEvent_none_iff` 精确刻画“当前不停止且此后无事件/无停止”；
`nextEvent_none_diverges` 将这种逃逸转为真实原生执行的发散证明。
`nextEvent_native_reaches` 证明原 program.step 确实抵达完整分支端点，
而非在停止以后继续总返回映射。分析只忘记路由不读的上层整数商；原生
执行仍保存完整上层分支。接口是整数分支表示，没有假设能从任意复数
表示有效解码整数。这个分析器不参与原程序的路径生成。

统一编译已在 `Research.Atlas` 核验：`Symbolic.nativeTable_correct` 对任意
程序 P、基点 p、整数方向 v、根 q 一次构造同一张有限表，并对所有 u∈Z
证明它恰好等于 `nextEvent P (p+u*v,q)`。表中守卫只含线性不等式、整除
及布尔组合；时间和两个输出坐标是带精确整除条件的有理仿射式，根固定。
`rootPieces_sound` 同时组合两侧条件贡献，再计算控制余数，不把两侧命中
错误地分开处理。`Guard.tail_periodic` 给出两端有限周期结构。这里并未
假设首次返回预言机、提供目标终点，也未新增路径原语。

`Iteration.native_event_halting_iff` 进一步证明整个事件迭代与原执行的
停机谓词等价。无事件逃逸用永不接受的分析标记表示；成功的非停止事件
消耗严格正数个原词返回。无限次事件仍可发散。上述结果还不是判定程序：
有限符号表描述一次返回，反复迭代有理仿射式仍可能具有复杂行为。

候选 C 的原始形式：在有效 guard 细分后的保守有限图中，只取定义域无界且斜率非零的
返回边；若这些边组成的图中所有有向闭路都满足

    μ_γ = Π_{e∈γ} |a_e| = 1

时，原程序停机可判定。思路是寻找各截面的正有理尺度。射线采用向外的
非负参数时，无界有效边的斜率应为正；缩放后只需带有限控制、同余守卫
的平移，不必在原机器增加方向寄存器。下文已将充分条件推广到 μ_γ≤1，
并允许严格收缩；原始等倍率思路不再是全部判定依据。
此处仍允许二维无界运动、反向运动和两个记忆的实际反馈。

倍率乘积在截面仿射重参数化及强制细分下应保持；任意状态重编码下的
保持性未证明。量化有效抽象图的所有闭路只给充分条件：伪闭路可能排除
本来可判定的程序；不能改为查询“哪些闭路真正可达”以消除此问题。
例如偶数上的 2u+1 与奇数上的 u，在粗图中有倍率 2 的自环；按奇偶细分后只通向
奇数吸收分片。因此不能宣称该保守证书对任意同余细分保持不变。
更内禀的候选是“存在有限、可核查的分片横向尺度证书”，而非要求某个
粗图必须通过；证书包括明确守卫及正有理尺度，不查询真实闭路可达性。
是否能完全有效地综合这种证书、它是否必要，均未主张。

最强反例检验：把既有通用编译器转成同一事件描述。若所有持续闭路倍率
仍为一，则 C 或提取过程必须有错。非单位倍率本身也不推出不可判定性，
例如单纯倍增；必须另给与停机保真相连的严格归约。

双反馈试金石采用四根原生词表，根 3 停止：

    W₀=A_L⁻¹ A_R² B_L,  W₁=A_R⁻² A_L B_R,  W₂=A_L⁻¹ B_L³ C⁻².

其规范事件集为 E={x=1 或 y=2}。记 H_q(u)=(u,2,q)、V_q(u)=(1,u,q)。
大正参数下的手算首次事件循环是

    H₀(u) → V₀(2u) → V₁(2u) → H₁(u) → H₀(u−1).

四边斜率为 2、1、1/2、1，乘积一。横截面尺度取 2，竖截面尺度取 1，
前三次转接保持缩放后的参数，最后一次减 2。两个记忆反复控制真实零条件
提升，位移秩二，既非单通道，也非统一漂移。有限例外、奇数逃逸及途中
停止都要单列；尤其 V₀ 到 V₁ 的中间事件不能因当前行不读它而跳过。
`ReturnWitness.program` 保留这个原生词表。四次可组合事件、奇数逃逸及
途中停机已由六个普通 `decide` 闭实例核验，再由通用定理连接真实路径提升。
参数化循环公式及完整符号图尚待形式化；这些闭实例不替代全参数命题。

已有理论定位：弹道首次命中导出分段仿射返回已有 pseudo-billiards / PAM
先例 [5]，整数分段仿射及 Collatz 型模拟也已有直接研究 [6]。潜在增量是
从原生覆盖词严格提取含离散同余、停机及逃逸的完整描述，并找到对适当
几何表示变化稳定的能力条件。实/有理 PAM 与整数同余系统不能混为一谈。

## 当前结果：远场闭路的横向 character 与停机判定

当前获得的是一个充分条件定理，适用于现有原生程序的精确整数准备态和
离散返回语义。记每行下层 deck 位移为 δ(q)，净条件支撑外的根后继为
τ(q)。取整数 character ℓ(x,y)=a*x+b*y，a,b 均非零。几何条件是：
对每条中间根均不停机、最终根返回起点的远场闭路 γ，其下层净位移 Dγ
满足 ℓ(Dγ)=0。

这并非所有 Monodromy 程序自动满足的性质，而是从原生路径数据中有效
筛选程序类的条件。`FarRealization.native_prefix` 和 `closed_root_return`
证明每条这样的有限远场闭路，都能从显式算出的足够远正分支真实执行；
终点保留完整上层标签，下层净位移正是有限词轨道给出的 Dγ。
远场指路径词返回作用的净支撑之外；不要求词内每个条件门都不触发。

`ClosedDeckZero` 只量化上述非停机原始远场闭路。
`holonomyCheck_iff_closedDeckZero` 证明有限算术检验与该几何条件等价；
`holonomyCheck_iff_potential` 又证明它等价于存在有限根上的整数势 h，使
每个非停止行满足

    ℓ(δ(q)) = h(τ(q))−h(q).

势函数由有限数据直接计算，见 `FiniteDrift.cyclePotential`。构造采用
公共周期上的整数平均：窗口分子的变化恰为周期乘以整数边权，因此
Euclidean quotient 精确保留所需势差；没有假设平均分子整除周期。
检验中将停机根补为零权吸收点；该补全只用于有限图计算，几何等价定理
已消除它，未把停机后的自环当作原生执行。

由此得到 I(x,y,q)=ℓ(x,y)−h(q)。`farNext_conserves` 证明它在远场保持；
`nextEvent_defect` 对每个成功的非停止事件 s→s' 给出

    I(s')−I(s) = h(τ(s.q))−h((next P s).q).

增量只取有限多值。a,b 均非零的作用是横截性：I 在两组探针线上都能
无损确定剩余记忆参数。`section_height_bound` 给出显式 properness 界，
`SectionCode` 给出含精确整除守卫的规范编码及双向还原；两记忆仍可在
完整二维状态空间中运动、被读取并反馈。

`Symbolic.heightTable` 直接从原生词、首词根分片和真实首次事件表编译
有限守卫整数平移，已证明 sound/complete。停止标签优先于截面编码，
覆盖截面外停止；无匹配仅在有效编码上才解释为事件逃逸。
`NativeDecision.related_step` 证明完整事件迭代与该分析表逐步对应，
`halts_correct` 给出任意整数标签下的原生停机布尔判定。
`holonomy_halting_correct` 将该算法直接接到上述几何闭路检验。
这些整数高度与有限标签用于分析；原生计算仍执行原来的路径词。

判定工具 `PeriodicCounter` 给出统一有界位移、双侧周期平移规则下的
首次停机高度及有限搜索界，中间有限带内允许任意有界更新，两端规则
可以不同。`GuardTranslations` 从有限线性/整除守卫有效算出周期和界，
并证明其布尔判定器原始递归。`lineHalts_primrec` 和
`input_halting_primrec` 将有效性接回项目既有固定数值输入接口。
`no_holonomy_hardFunction` 严格排除该类实现原有不可判定域函数。
`exists_undecidable_outside` 复用原通用性构造，证明存在固定输入域不可
判定的原生程序，对每个横向 character 都无法通过检验；这是严格能力
对照，不是“每个未通过检验的程序都不可判定”。上述接口及定理强度
保持既有定义；这些结论没有扩大到任意非整数复数初态。

四根双反馈程序通过 a=2,b=1 的有限检验。其远场循环位移 (-1,2)、
(1,−2) 被同一个 character 消去；对应势为 h(2)=2、其余 h=0。
所有成功非停止事件的高度增量属于 {0,−2}。两个不同初态的实际控制
返回位移 (-1,2)、(1,−4) 则线性独立，行列式为2。因此这里约束的是
远场闭路，不是把完整有条件控制图限制成一维；两个记忆实际参与反馈。

原创性定位需要继续审查。闭路权重为零与势函数等价、有限控制修正和
一计数器判定属于经典数学。尤其 [9] Lemma 6 / Remark 8 / Section 5
已经将有效半线性、有界差值的截面关系转为一计数器问题，该部分不依赖
其主定理的交换对称假设。[2] 的循环维数与 place invariant 也提供直接
背景，但其无零测试的 VASS 结果不能直接覆盖当前完整有条件返回图。
当前模型的具体增量是原生路径数据、可执行闭路位移、横截面与有效判定
之间的严格构造链；这两篇文献的有限核对不足以确认其原创性。

证书不是必要条件。`IndependentCycles.program` 将右记忆每次减二改为
减三，保留相同五个原生门、四个根及两个记忆。`halts_correct` 已完整
证明全部整数准备态的显式布尔停机判定；`holonomyCheck_iff` 证明它只能
通过零 character 检验。`both_memories_matter` 给出保持同一初始根时，
分别改变任一记忆就能改变停机结局的严格见证。其远场闭路位移 (-1,2)、
(1,−3) 独立，因此“无共同非零 character”既容许可判定程序，也容许
既有不可判定域实例。2/3 收缩返回图目前仍仅手算，未作为正式定理使用。

## 新结果：精确仿射返回与非扩张闭路

`NativeAffine.table` 从原生 `nativeTable` 与目标截面分片直接生成有限表。
截面参数取 h=x+y，有限标签保存探针轴、轴值及根；该选择不要求任何
FarIntegral.rows 或共同势函数。`entries_sound`、`entries_complete` 和
`compiled_dom_iff` 已证明全事件对应及完整停机域保真，包含截面外停止、
无事件逃逸、负斜率、整数精确性及有限表优先级。分析不改变原生执行。

每个条目写作 h'=(A*h+B)/D，D>0，并显式保留 D∣A*h+B。
守卫是线性不等式、整除条件的有限布尔组合；不是在所有整数上自由作
有理数除法。`Affine.rescale_exact_eval` 与 `rescaleGuard_image` 证明改变
截面尺度时原整除域保持。仅检查新分母是否整除会错误扩大定义域。

`ReturnGains.check_correct` 给出有限正倍率图的有效闭路检验。令
μ_e=|A_e|/D_e，忽略常量重置边。负斜率先转换为正反向参数图；
以下闭路指转换后的有限语法图。条件

    每条有向闭路 γ 均满足 Π(e∈γ) μ_e ≤ 1

等价于存在正有理截面尺度 λ_q，使每条边满足
λ_target*μ_e≤λ_source。`scale_edge` 直接计算尺度；其构造删去不增加
路径倍率的重复顶点闭段，只须考察有限长度路径。`integerScale_affine_le`
清除共同分母。此等价及可计算性是有限加权图事实，不单独构成原创理论。
图包括所有候选条目；不查询哪些闭路可达，故检验只是语义上的充分条件。

`orient_dom_iff` 处理负斜率：正反向参数图是冗余分析坐标，不是新增原生
寄存器。`related_dom_iff` 保留缩放前后的停机与发散，且明确处理无匹配
进入 escape 时整数无关的约定。`signedCycleHalts_correct` 已将有限检验
接到原仿射表完整执行的布尔判定；并未删去控制出口或整除守卫。
`Guard.isBounded_correct` 有效判定条目含整除测试的定义域是否有限；
`finiteTable_step` 把这类条目展开为精确的常量返回，保持整个优先转移函数。
`NativeAffine.returnTable` 使用该预处理，`check` 计算上述闭路证书，
`halts_correct` 将 `check=true` 直接接回任意 Labels 的原生 eval 停机域。

判定机制不是把除法压入固定有限余数商。归一化后，单位斜率阶段具有
有界位移和完整的双侧周期选路；其他阶段满足统一的严格收缩界。
`Nonexpanding.first_stop_height` 对“任意多次平移／收缩交替”的首次停机
轨道给出显式高度界，再以有限状态计数得到 `halting_bound`。
无限执行可以无界；算法只需要证明每条最终停机的轨道有受控首次停机
时间。`AffineDecision.iterate_height_le` 还证明归一化表每次返回后的
坐标大小至多为 |h₀|+n*offsetBound，含发散轨道；这不是物理时间或路径长度界。
该条件不强制单向漂移；具体双反馈实例是否通过检验仍须分别核验。


## 原生伸缩的下界与尚待解决的问题

`NativeFirstReturn.multiply_firstReturn`、`divide_firstReturn`、
`restore_firstReturn` 证明既有固定原生词表在 dispatch 截面上实际产生
p*N、整除时 N/p、失败时保值，并证明途中没有更早的 dispatch 返回。
`TwoPrimeReturn` 进一步将任意普通双计数器源机放入原有三通道编码，
第三源计数器始终为零，原生数值码恰为 2^X*3^Y。
`eval_iota` 保留完整源结果、停机与发散，`step_firstReturn` 给出同一
固定原生程序中每个源步骤的正首次返回。这里的 FirstReturn 关系本身
不假定可逆性，不能据此扩充已有可逆编译定理的适用范围。
`TwoPrimeBoundary.primrec_inputLabels` 证明新输入准备为原始递归；
`native_eval` 保留完整源结果，`every_partrec_domain` 实现每个部分递归
停机域，`exists_undecidable_halting` 给出一个固定两素数原生词表的
不可计算停机谓词。该接口的有限输入控制依赖固定源程序；尚未声称新的
统一数值输出读出定理。

## 截面统一与扩张反例

`SectionBridge.dispatch_on_section` 已证明：合法清零工作坐标的 dispatch
配置位于同一原生程序的 stop∪E，依据真实词的净 profile 支撑，而不是
因为词里出现过某个零门。任意工作坐标的 Boundary 本身不满足此包含。
`Returns.endpoint_eventTrace` 对每条逐词不停机、终点属于 stop∪E 的有限
执行，证明其分解为连续真实 nextEvent，总词时间精确保留；`EventTrace`
是证明证书，不是新执行器。advance 的抽象 FirstReturn 关系本身不保证
途中不停机，因此该分解定理显式要求原执行的 safe 条件。

`NativeAffine.sectionCode_dom` 与 `SectionBridge.every_partrec_event_domain`
已使上下界使用同一张 `NativeAffine.returnTable`，不是各自另造的表示。
初始编码 `initialCode` 明确使用原始输入及规范事件编码。
`initialCode_primrec` 已证明其有效性：编译器净支撑包含于零轴；正的
初始左记忆使截面选择只依赖有限输入头码，因而化为有限 lookup 与整数
缩放。`every_partrec_effective_event_domain` 显式构造有限控制编码，
使每个部分递归定义域落在同一原生 returnTable 中；
`exists_undecidable_event_halting` 给出其不可计算停机实例。
这是有效停机语义的统一，尚未新增统一数值输出接口，也不替代原有结果。

`ExpansionCounterexample` 是原有四根结构的另一个词表，使用相同五门，
只将右向扫描每次减三改为减一，停止根仍为3。其 `halts_correct` 对全部
整数准备标签给出完整算术判定；`both_memories_matter` 证明分别改变任一
记忆都能改变同根初态的停机结局。

同一 E={x=1 或 y=1} 上，令 V_q(u)=(1,u,q)、H_q(u)=(u,1,q)。
`expanding_event_cycle` 已对所有整数 u≥1（u=n+1）核验三个精确首次事件：

    V₀(u) --2--> V₁(u+1) --u--> H₁(u+1) --(u+2)--> V₀(2u).

箭头上的数字是实际原生词返回次数，途中没有漏掉事件或停止；下一轮
仍在同一截面、同一定义域。`doubling_firstReturn` 另在真实 root-2 截面
给出 n↦2n，时间3n+4，证明正首次返回及原 Program.step 的实际可达性。
因此原生几何确可同时容纳扩张可判定程序与已有不可判定程序族；扩张
自身不是停机不可判定性的充分条件。这里没有借用 check=false 作为证明。

## 原创性审查与下一个问题

整数同余仿射计算及 FRACTRAN 式组合有经典来源，[10] 更给出有限整除
守卫和有理乘法的不可判定性。Kohl [11] 讨论 rcwa 的模数 tame/wild；
其问题不同于停机。[12] 的单路径线性约束循环亦不能直接代替本判定。

最接近的新文献是 Nashida [13] r3，Theorem 4.1 / Lemma 4.3：在其
正性保持、二幂分母、奇正斜率、纯余数分支的指定类内给出判定与整数
权重构造。其证明也能给逐输入判定，lossless 单位平移及无界发散均有
处理；不能把它弱化成仅验证给定证书的可靠性。该文 Lean 部分形式化
证书 soundness 和实例，完整判定算法的证明位于论文。最大简单路径积
构造尺度与当前方法实质重合；更早的严格收缩图方法见 [14,15]。

比较中已排除一个伪增量：原始控制图里单位环与收缩环共处一个 SCC，
不代表余数细分后仍然如此。奇数加2、偶数除2的例子细分后即分离。
任意分母、负斜率、阈值、有限例外及优先级是与 [13] 的适用范围差异，
尚不是原创性证明；一寄存器多项式更新的判定结果 [16] 也是直接基线。

## 原生首次返回的几何正常形（已形式化）

`ParallelReturn.nextEvent_mem_spectrum` 从原词与实际首次命中定义构造
有限的“时间、自由坐标位移”谱。固定源探针方向、轴值及根后，每个
非停机且命中同向探针的严格首次返回都落入此谱；两个方向、所有正负
输入、交点、零漂移及首词即返回统一覆盖。`nextEvent_time_le` 给原词
次数的有效界，`nextEvent_height_mem` 给共同参数 h=x+y 的有限平移谱。

`NativeAffine.entries_parallel_slope` 直接接原编译表：若非停止目标与
源同方向、完整 enabled 守卫定义域无界，则其精确仿射系数 A=D。
水平规范编码排除的交点仅构成有限异常；旧整除域没有放宽。结论针对
一次原 nextEvent，不能用于跳过中间事件的宏，亦不能独立重编号两端参数。

`Carrier.next_eq` 说明：排除所选词自由侧的有限净 profile 后，首词的
返回根固定，首词后记忆只是固定基点沿自由方向的平移。因此后续 far
载流及周期 deck 漂移 d 对源自由参数不变。`Transverse.far_affine` 用
有限前缀／周期相位着色选择两个输入，导出横截直线间的系数必要法则。
时间见证只在证明中选择，不参与运行。

`NativeAffine.entries_transverse_slope` 已将该法则接到真实无界跨向条目。
令 s,t 是源、目标探针的切向 deck 向量，d 是源 carrier 的周期漂移，则

    det(d,t) ≠ 0,       det(d,t)*A = det(d,s)*D.

所以固定源截面的所有无界跨向条目有同一倍率 det(d,s)/det(d,t)；目标
根、偏移和守卫仍可不同。`phaseCandidate_transverse_coefficients` 核验
候选构造本身的同一系数律。`Transverse.ratio_change` 证明共同非奇异
整数线性换坐标保留横截性及该比值，尚未证明完整五门语言在任意换基
下闭合。平行流的横向仿射 Poincare 结构有经典背景 [17]；行列式恒等式
本身不单独算作新的几何计算规律。

d 是完成原词后离散返回的周期位移，未断言实际连续提升轨迹是一条
直线或自主恒定流。整数命中不能从倍率恢复。`CrossAxis` 使用单根、一个固定原词，实现
所有 A,D,n>0 的真正首次事件

    (0,D*n,m) -> (A*n,0,m+1),    成功域恰为 u>0 且 D|u。

`actual_lifts` 保留两层真实路径提升。相同倍率1的 (A,D)=(1,1)、(2,2)
在 u=1 上的实际首次返回不同，见 `same_gain_different_domain`。
该基准程序的停机根为空，上层写入不反馈改变下层漂移；它证明单边
倍率可实现及倍率丢失整除信息，不是额外的通用性或双反馈构造。

## 从原周期漂移得到可判定片段（已形式化）

`NativeAffine.Calibrated` 对两方向给正整数尺度 kV,kH，只对满足下述
`crossingActive` 的源 carrier d 检查异向目标探针 t 的倍率，要求

    k_target*|det(d,s)| ≤ k_source*|det(d,t)|.

同向条目由几何正常形自动为单位斜率；跨向条目由上述系数律得到缩放
后非扩张；有限域条目精确展开为常量返回。`calibration_checked` 接回
现有 cycleCheck；`calibration_halting_correct` 判定所有原始 Labels 的
原生停机。几何校准类因此包含于此前一般仿射 cycleCheck 通过的类；
本轮增量是正常形与原路径直接给出的几何证据，不是另造更强判定器。
这里只增加证明坐标，没有改原生路径、状态或停止规则。

`calibrationGraph` 从规范截面对及 carrier ratios 构造两顶点有限图，
不是查询真实可达闭路。`calibrationSynthesis_iff` 严格证明它的布尔检查
成功，当且仅当存在一对正整数尺度通过上述几何条件；成功时自动计算
`calibrationScale`。`synthesis_halting_correct` 给原运行判定的终点。
当前版本已用精确的局部活动判据排除停止源、平行截断和周期自由漂移
为零的 carrier，替换此前的全源保守约束。`entries_activeCrossing` 保证
每个无界有效跨向原条目都被保留，有限域仍精确常值化。图中连续的边
未保证能由同一整数输入轨道串接；这里决定的是校准证书的存在。

同一个 `IndependentCycles.program` 通过自动综合，见
`calibration_synthesized`；`calibration_outside_holonomy` 同时证明它不能
通过任何非零旧 character 证书。`both_memories_matter` 保证两个记忆
都实际影响停机。它说明新条件覆盖旧证书之外的具体双反馈实例；尚未
证明旧类整体包含于新类，故不宣称集合意义的严格超类。

同一 `ExpansionCounterexample.program` 的 `calibration_rejected` 与
`no_calibration` 排除所有两轴尺度，但原 `halts_correct` 仍完整决定其
停机。证明直接用其实际两向 carrier 的倍率1和2，不把检查失败当发散。

`AffineDecision.halting_primrec`、`signed_halting_primrec` 已将显式界和
坐标传送接成原事件表 code 域的 PrimrecPred。全部实际 Labels 的布尔
正确性另由原生定理保证；此处未额外形式化任意 Labels 到首事件编码
整个预处理的 Primrec 性。`exists_hard_uncalibrated_event_table` 保留
同一个两素数源程序、同一显式控制编码、同一 returnTable，同时证明
其停机域不可计算且自动几何综合失败。因此失败侧确实同时包含可判定
与不可判定程序。该证明只排除证书覆盖，没有找出在不可判定运行中真正
反复使用的破坏条件；它是候选验证所需的下界，不是新的必要充分分界。

## 哪些跨向首次返回具有无限输入域（已形式化）

固定一条源探针及根，`Carrier.crossInputs` 收集全部 signed 整数输入：
原始 `nextEvent` 返回非停机端点，且端点属于另一族探针。允许交点。
E 是全部非停机行净支撑的并；命中 E 不保证目标根当前选中的词真的
在该点触发条件写入。`ExpansionCounterexample.section_hit_without_write`
核验具体状态 ((1,4),1)：它在 E 上，但两净读取均为0，完整整数后继为
((2,3),1)。这里刻画实际截面返回，未等同于因果反馈活动。
`activeCrossing_iff` 与可计算的 `crossingCheck_correct` 精确证明其无限
当且仅当

    源根不停机；首词后的 projected parallel-or-stop 首命中为空；
    carrier 周期在自由方向漂移非零；另一族探针非空。

`crossInputs_subset_of_parallel_some` 用同一个首命中时间界枚举输入的
有限容器；`crossInputs_subset_of_stationary` 只枚举前周期和周期各相位。
两个容器均保留首词的有限 profile 例外。旧 Atlas 的完整有限守卫已
原则上允许判定此输入集的无界性；新增的是原词与漂移上的闭合条件及
解释，不是新的局部可计算性。反向构造一条整数参数射线，
用周期命中证明真正的 `firstFar` 存在，再排除停机及同向事件，得到实际
异向首次返回。没有将任意远端命中当作首次命中。

无限指输入集；射线可仅趋负无穷，输出也可有界或常值。定理适用于
当前 Z² deck 格子、一维源探针和完成原词后的离散净支撑截面。有限
时间和有限目标探针能唯一确定源自由参数，是证明中实际使用的维数
条件。对更高秩覆盖或不同截面的推广须重新检验，尚未建立。

## 精确根反馈与原生执行（已形式化）

`FeedbackReturns.feedback` 检查下一根是否偏离本行 `farTurn`，而不是
比较下一根与当前根。`feedback_iff` 精确给出

    feedback(s) = true iff d 不整除 f_q(x)+g_q(y)。

因此全局截面命中、所选行支撑命中、净上层写入非零、根反馈是不同
概念。`FeedbackCounterexamples` 核验交点抵消、非零 degree 倍数写入、
别行支撑以及 ballistic 程序的反例：它有无限真实跨向截面输入，但
所有状态都没有根反馈。根反馈本身也不保证下一路径词不同，多个根
可对应同一词；行为最小化尚未建立。

新的 `firstFar` 对每个有限控制周期相位计算 `profileTimes`：非零
漂移坐标命中该行有限支撑的时刻。其外两个净读取分别恒定，零漂移
坐标保留其实际读取值。算法只测试这些时刻与最早非例外点，后者在
例外数+1范围内求出。真正的根反馈测试保留相消与模 d 关系；各相位
的最早候选和有限前缀共同决定全局最早命中。

`nextEvent_sound`、`nextEvent_none_diverges`、`native_eval_eq` 将该分析
连接到原词迭代、原停机规则及真实路径提升。最后的等式保留完整原生
Part 结果；完整上层仍由原 `nextInt` 累计，未用无反馈区的 far shadow
替换。`native_reaches_of_safe` 提取共用证明，原全局截面和新反馈首返
均复用，避免两套安全提升证明。

`SilentPreprocessing.silent_vertical_preprocessing` 给显式实例：从旧
全局竖截面的 (0,n+1,q0) 出发，精确根反馈首返用 n+1 步到 (0,0,q0)，
初态无根反馈。它是进入新截面的预处理，不能用来反驳真正反馈源之间
同向返回的候选定理。旧全局截面的 spectrum、ActiveCrossing 和校准
仍用于原已证语义；尚未把它们直接移用于新反馈截面。

## 任意有限重复仍不足（已形式化）

`GuardedCycle` 使用同一两根原生程序和原全局零轴截面：

    W0 = zeroLeft ; left^-1 ; right ; right
    W1 = zeroRight ; left ; left ; right^-1 ; right^-1 ; right^-1。

两个探针确实改变选路。对全部 n∈Nat，真实首次返回为

    V(n)=(0,3n-2,q0) --n+1步--> H(n)=(2n-1,0,q1)
    H(n) --2n+2步--> (0,4n-1,q0)。

完整圈 `Lap n m` 当且仅当 3m=4n+1，倍率4/3。两条边和圈的输入域
均无限；`arbitrarily_long_laps` 实现任意给定有限圈数。可是 `lap_fuel`
证明 v3(m+1)+1=v3(n+1)，所以 `lap_prefix_bound` 给固定输入的圈数
上界，`no_infinite_laps` 排除任何同一输入的无限圈链。整数全分支状态
没有复位，实际完整提升由原 `nextEvent_native` 保留。

该程序 stop 恒 false；以上是指定圈链的有限性，不是原程序停机。
它与已有可无限倍增而可判定的原生例、两素数通用族形成三方基线。
估值消耗机制是经典理论 [13]；新增的是这里的精确原生实现与强反例：
逐边无限、合成域无限、任意有限重复均可实现，仍不保证同一输入无限
重复。未来判据必须保留整条运行的整数域相容性。

## 有理 holonomy 与有限返回核（已形式化）

`Research.Holonomy` 中的 `PowerPresentation.Certificate` 给每个有限
截面有理坐标 alpha_q*z+beta_q，并给每条非恒定、非终态返回一个
整数 j。两条有限系数恒等式要求原返回把 z 送到 rho^j*z；不是先
假设轨道具有这一形式。`iterate_represented` 从原始优先级、原守卫
和原 exact 整除条件推出：每个非终态都属于有限种子集的幂轨道。

零斜率 live 返回保持其原常量结果，只增加有限的 resetSeeds；进入
终态的整数不作额外限制。终态之后未执行的行由 `haltTrim_stopped`
证明可以忽略。这些均是分析约简，未给原生机器加入寄存器或规则。
不变量直接作用于原 step。

设 rho=a/b 已约分且 |a|,|b|>=2。`RationalLattice.integral_zpow_bound`
证明：若 c+u*rho^k 是整数、u非零，则 |k|<=|u.num*c.den|。核心是
整格强迫 b^n 整除固定清分母系数；负指数交换 a,b。u=0 的固定轨道
另行纳入同一有限样本集。有限性因此来自整数分支格与 holonomy，
未作为状态空间假设输入。

`mixed_halting_bound` 给出实际可计算的有限搜索范围；
`mixed_halting_correct` 证明布尔搜索与原仿射表的停机域等价。
`NativeAffine.powerHalts_correct` 将给定表证书接到任意原生 Labels
和实际路径提升语义。原生实例采用下述直接字符证明；未完成的整表
数值展开稿不作为数学证据。

另已证明 `Guard.power_periodic`：正整数生成元的幂采样具有可计算的
阈值与正周期，保留非互素模数。这为分母为1、幂轨道无界的一侧提供
必要工具；整个虚循环 holonomy 的判定定理尚未建立。

## 原生扩张实例与直接字符

`ExpandingHolonomy.program` 保留同样四根和五种回路，只把原首词的
两次 right 改为四次。三个完整原生输入已证明：

    ((1,-1),0) 三词停在 ((0,0),3)；
    ((1, 0),0) 两词后进入无事件发散尾段；
    ((0,-1),0) 一词后进入另一无事件发散尾段。

`both_memories_affect_halting` 因此检验的是实际停机差异，完整上层未
复位。`character_step` 从全部原词规则直接给出根上的线性字符：

    chi_0(x,y)=12x+3y-36, chi_1(x,y)=12x+4y-48,
    chi_2(x,y)=12x+3y-48。

只要目标未停机，q0且x=1的真实条件绕数满足3*chi(next)=4*chi；
其余原词保持chi。普通段的系数分别消去(-1,4)、(1,-3)漂移，换根时
由常数项补偿。`character_first_return` 进一步证明真实首次返回具有
同一规律：首词之后没有事件，故其余实际提升保持字符。证明涵盖
截面外输入，只要求目标未停；没有将远场直线当成完整上层状态。

`family N` 仅以静态N替换首词的right卷绕次数，`program=family 4`。
`family_character_step` 对任意自然数N从原词推导仿射字符Psi：

    q0: 3N*x+3y；q1: 3N*x+N*y-3N；q2: 3N*x+3y-3N。

条件换根时3*Psi(next)=N*Psi-9N，其余非停目标步骤保持Psi。
`family_normal_form` 证明：N=3时平移-9；N!=3时以9N/(N-3)为
中心，倍率为N/3。N=0的字符投影退化，不能据此判断原提升可逆性。
N4的chi=Psi-36仅在运行根成立；终态不作此去中心等同。分母消失
本身也不推出不可判定性，尚未证明全家族的停机分类。

这些给4/3 holonomy直接几何来历，不是轨迹拟合。
`no_axis_calibration` 与 `axis_calibration_rejected` 证明该程序在旧
两方向几何校准之外；尚未把它扩大为排除一般 `NativeAffine.check`。

## 原生返回的 proper character 停机判据（已形式化）

`NativeCharacter.Certificate` 直接针对原 `Returns.nextEvent`：给定
整数值字符chi、每个值的有限纤维覆盖函数、有限素数集P和严格正
整数权w。非停真实返回满足 b*chi(target)=a*chi(source)，其中非零
a,b的素因子均在P内，且其加权素数指数预算相等。

`PrimeBudget.ExactStep.invariants` 从此等式推出零值保真、预算守恒、
P外素数指数保持。设M为初值的加权预算，则每个非零后继字符的
绝对值整除 C=|chi(initial)|*(prod P)^M；由C的正负约数得到有限
候选。`integer_sequence_bound` 允许任意有限合法交错，特别涵盖
2/3、5/3及其逆元共享同一三素数预算的情形。

proper性将有限字符值转回有限个可观察返回端点；未预设整条轨道
有限。`searchStates` 由这些端点、原输入及其真实一步像构造，涵盖
截面外初值、时间零停机及最后终态；none保持原有吸收发散含义。
`iterate_mem_searchStates` 和 `finite_return_orbit` 对所有返回轮数
成立，不要求未来会停机；原生停机界由此直接推出。

`NativeCharacter.halting_bound` 与 `halts_correct` 闭合到原
`program.eval (Labels.prepare labels)`。算法相对于给定value/fiber
函数有效；纯存在的抽象证书尚未另证为 `ComputablePred` 定理。
有限性针对决定后续选路的 `Returns.State` 观测，完整上层整数m
持续保留；既有投影定理严格保证原覆盖执行的停机域保真。

`ExpandingHolonomy.characterCertificate` 给出全部显式可计算数据：
P={2,3}、w(2)=1、w(3)=2，原词字符，以及
`fiberCandidates 4 (chi+36)` 的六点覆盖。
`family_fiber_mem` 和 `character_fiber_mem` 直接证明此覆盖；
`character_first_return` 给4/3或恒等传输。`ExpandingHolonomy.halts_correct`
由此对任意完整Labels证明实际原生停机判定，避免整表数值反射。
独立运行算法对上述三个已知输入及chi=0的((1,8),0)，得到
(true,false,false,false)；最后一个完整原生状态八词回返已另经内核
核验。这些是边界检查，正确性依据仍是对任意Labels的总定理。
该实例两个记忆均影响停机，并含真实扩张返回；它仍属于结构性
充分条件的实例，完整必要性与原创边界尚待研究。

原单倍率情形由 `Certificate.ofCyclic` 统一构造同一证书：P取约分
分子分母的素数支撑，分子支权重取分母总素数重数、反之亦然。
`PrimeBudget.zpow_exactStep` 保留负倍率与任意负指数；
`cyclic_halts_correct` 保留原数学范围。原生分析使用同一搜索实现。

## 共同中心的障碍与真实闭合返回

`AffineHolonomy.common_fixed_point_iff` 核验经典仿射事实：一族
有理仿射变换有共同固定点，当且仅当两两交换，且倍率1的成员
均为恒等。非交换的形式交换子是非零平移。这里只研究有理延拓，
尚未由此断言对应逆路在原守卫域内可执行。

`ParityCenters` 给更强的严格反例：同一控制上两个倍率均3/2的
原优先级守卫返回，有各自中心0和3，却无共同中心。真实整数更新
是x->3*(x/2)，对x>=4严格增长；无限轨道不使用任何形式逆路。
其形式交换子x->x-3/4也直接说明不能将群计算当整数执行宏。

对原四根几何，`native_winding_dispatch_return` 直接证明统一闭合
返回：任意N>=0,B>0,n>=1，从完整Labels ((1,B*n-N+B),0) 出发，
原程序实际运行2*n+2词到 ((1,N*n-N),0)，每个前缀均安全，上层经
真实提升回到0。`winding_dispatch_first_return` 证明这是q=0且x=1
截面的首次正返回；词数是证明结论，不是外部控制器输入。
若B*(m+1)=N*n，则目标为同截面的参数m，诱导n->(N/B)*n-1。
继续正参数宏还需m>=1；非整除时的后续行为未由此定理替作停机。
这些倍率来自两组静态卷绕词，3是原逆绕数的特例。
`family_table` 精确证明B=3时旧词表逐根保持，旧公开定理保留为
同一实现的专门化；未增加原语、状态或第二套trace。

失败猜想亦保留：把正权指数和误作不同素数底数乘积的不变量，
会被合法3->5推翻。`PrimeBudget.unequal_bases_counterexample` 已
核验；正确有限界采用统一素数乘积的幂和整除关系。

## 下一结构问题（候选，尚未形式化）

混合有理生成元解决了当前循环 holonomy 的一个分支，不是完整
Theorem IV。继续检验有有限可核验证书的一般虚循环仿射 holonomy，
并研究不必先化为单指数的多生成元情形。

后一个候选从闭路holonomy的有限素数 valuation lattice L 出发，
研究span(L)与非负正交锥的交 C。应先通过chart尺度消去树边，避免
将坐标选择引入的边倍率当成闭路不变量。重点问题是：C零维能否
通过可有效综合的严格正赋值权推出原生有限返回核，
C一维能否有效覆盖为有限整数射线，并保留全部原守卫后决定停机？
这是待证问题；不能把群秩、素数个数或锥维数直接当通用性定理。

共同 affine center 与平移 holonomy 不能省略，形式群词也不能当
可执行原生宏。整数域、同余守卫、根相容与中间路径提升仍须全部核验。
`MixedCenterCounterexample` 已在原仿射分析语言中严格检验前一要求：
两个倍率2/3、3/2的exact守卫映射在3Z上合成为x->x+3，产生无限
整数轨道，并且不存在相容的控制依赖中心。因此单生成mixed倍率群
不足以推出有限轨道。这是分析语言反例，不是新增原生程序或不可
判定性下界。
已有两素数原生通用模拟是下界基线，但其统一 holonomy 表示与群秩
尚待形式化。

这里的整除/素数资源有直接经典背景：Conway [21] 的 FRACTRAN，
Nashida [13] 的估值方法及 Petri 正不变量理论 [22]。原词到结构证书
的几何推导、完整适用类及边界两侧是可能产生新增结论的地方；当前
结果的独立数学原创性仍未确立。原词作用群的 membership [18] 也
不同于本模型内生控制的单点执行，不能换题。

本轮建立的是五门模型的几何正常形、可自动综合的充分条件及严格反例。
它仍待与既有计数器／仿射返回理论系统比较，推广到更广覆盖与路径提升
系统的结构性定理也未建立。Theorem IV 尚未建立。

## 已核实的原始文献

[1] Y. Zheng, Reachability in Vector Addition System with States Parameterized
by Geometric Dimension, CONCUR 2025, Definition 3.1 / Section 3.
https://doi.org/10.4230/LIPIcs.CONCUR.2025.38
[2] W. Czerwiński, R. Guttenberg, Ł. Orlikowski, H. Sinclair-Banks, Y. Zheng,
Exploring VASS Parameterised by Geometric Dimension, ICALP 2026,
Sections 1–2 and 6, Theorem 28.
https://doi.org/10.4230/LIPIcs.ICALP.2026.177
[3] S. Demri, A. K. Dhar, A. Sangnier, Taming Past LTL and Flat Counter
Systems, Information and Computation 242 (2015), 306–339, Section 2.
https://arxiv.org/abs/1205.6584
[4] O. H. Ibarra, Reversal-Bounded Multicounter Machines and Their Decision
Problems, JACM 25 (1978), 116–133. Reversal-boundedness is a separate classical
baseline; it is not assumed by candidate C.
https://doi.org/10.1145/322047.322058
[5] O. Kurganskyy, I. Potapov, F. Sancho Caparrini, Reachability problems in
low-dimensional iterative maps, Sections 2.2–3, author manuscript.
https://www.cs.us.es/~fsancho/ficheros/TurkuDef.pdf
[6] A. M. Ben-Amram, Mortality of Iterated Piecewise Affine Functions over
the Integers: Decidability and Complexity, STACS 2013, Sections 4–6.
https://doi.org/10.4230/LIPIcs.STACS.2013.514
[7] C. Haase, S. Kreutzer, J. Ouaknine, J. Worrell, Reachability in Succinct
and Parametric One-Counter Automata, CONCUR 2009. Its nonnegative counter
hypotheses require an explicit translation before use on our integer fiber.
https://www.cs.ox.ac.uk/people/stephan.kreutzer/Publications/09-concur.pdf
[8] A. Finkel, J. Leroux, G. Sutre, Reachability for Two-Counter Machines with
One Test and One Reset, FSTTCS 2018, Section 5, Theorem 9.
https://doi.org/10.4230/LIPIcs.FSTTCS.2018.31
[9] K. Jaros, Ł. Kamiński, M. Kądziołka, S. Lasota, Symmetric two-counter
machines, arXiv:2610.23495v2 (2026), Lemma 6, Remark 8, Section 5.
The main symmetry theorem is not assumed here.
https://arxiv.org/abs/2610.23495v2
[10] A. Dudenhefner, Constructive Many-one Reduction from the Halting Problem
to Semi-unification (Extended Version), Logical Methods in Computer Science
19(4:22), 2023, Definition 3.1, Lemma 3.7,
Corollary 3.8.
https://lmcs.episciences.org/12672/pdf
[11] S. Kohl, Graph Theoretical Criteria for the Wildness of Residue-Class-Wise
Affine Permutations, Definitions 1.1–1.3, Criteria 2.2–2.3, author preprint.
https://stefan-kohl.github.io/preprints/graphcrit.pdf
[12] M. Carelli, Loop Termination and Generalized Collatz Sequences,
ICALP 2026, arXiv:2605.15094v1, Sections 1–2 and 4–5.
https://arxiv.org/abs/2605.15094
[13] H. Nashida, Expanding cycles are not enough: a dichotomy for termination
certificates of generalized Collatz maps, preprint r3, 2026-10-02,
Theorem 4.1, Lemma 4.3; accompanying repository README distinguishes the
paper's decision theorem from its Lean certificate verification.
https://doi.org/10.5281/zenodo.23081448
https://github.com/harappa/collatz-termination-certificate-dichotomy
PDF SHA256 7be137f5a8c4518e4fd9d30ce3d137ca677c91a0f83abbc9b17c8889906a9b71.
[14] E. Yolcu, S. Aaronson, M. J. H. Heule, An Automated Approach to the
Collatz Conjecture, arXiv:2105.14697v3, Proposition 4.7.
https://arxiv.org/abs/2105.14697v3
[15] Keenan Monks, Kenneth G. Monks, Kenneth M. Monks, Maria Monks,
Strongly sufficient sets and the distribution of arithmetic sequences in the
3x+1 graph, arXiv:1204.3904v2, Proposition 6.5.
https://arxiv.org/abs/1204.3904v2
[16] A. Finkel, S. Göller, C. Haase, Reachability in Register Machines with
Polynomial Updates, Theorem 7 and Remark 8.
https://www.cs.ox.ac.uk/people/christoph.haase/home/publication/fgh-13/fgh-13.pdf
[17] W. M. Goldman, Projective Geometry on Manifolds, lecture notes,
version 2009-06-02, Section 5.1, pp.46–47. Parallel affine foliations induce
transverse affine structures and affine Poincare maps; the discrete integer
first-hit guards remain additional data in the present model.
https://indico.ictp.it/event/a09156/material/5/0.pdf
[18] M. Lohrey, B. Steinberg, G. Zetzsche, Rational subsets and submonoids
of wreath products, arXiv:1302.2455v1 (2013), Sections 3–5.
https://arxiv.org/html/1302.2455v1
[19] O. Bournez, O. Kurganskyy, I. Potapov, Reachability problems for
one-dimensional piecewise affine maps, IJFCS 29(4) (2018), 529–549,
Theorem 9. Its rational interval domain and branchwise prime-valuation sign
conditions differ from the current unproved holonomy certificate.
https://livrepository.liverpool.ac.uk/3023232/1/ip_reach_pam.pdf
[20] S. Jaax, S. Kiefer, On Affine Reachability Problems, MFCS 2020.
Integer affine updates have no exact division primitive; these results require
an explicit comparison before application to the present finite guarded calculus.
https://doi.org/10.4230/LIPIcs.MFCS.2020.48

[21] J. H. Conway, FRACTRAN: A Simple Universal Programming Language for
Arithmetic (1987), Sections 6–7. Prime exponents explicitly represent registers;
finite fraction lists and divisibility determine the execution priority.
https://www.cs.unc.edu/~stotts/COMP210-s23/madMath/Conway87.pdf
[22] S. Sankaranarayanan, H. Sipma, Z. Manna, Petri Net Analysis using
Invariant Generation (2003), Sections 2.3–4. This is a classical background for
linear conservation and bounds, not a proof for guarded rational holonomy.
https://theory.stanford.edu/~sipma/papers/tp03.pdf

-/

@[expose] public section

namespace Monodromy.Research

/-- Under the existing fixed effective I/O, uniformly drifting read coordinates
permit only partial functions with computable domains. -/
theorem uniform_computes_domain {degree : ℕ} [NeZero degree]
    {program : CoupledContinuation.Program degree} {function : ℕ → Part ℕ}
    (uniform : NativeWords.Program.UniformReadDrift program)
    (correct : Structure.Computes program function) :
    ComputablePred (fun input => (function input).Dom) := by
  have decision : ComputablePred (fun input : ℕ =>
      (program.eval (CoupledContinuation.Labels.prepare (NativeInterface.inputLabels input))).Dom) :=
    ForwardBoundary.computablePred_comp
      (initial := NativeInterface.inputLabels)
      (predicate := fun labels : CoupledContinuation.Labels =>
        (program.eval (CoupledContinuation.Labels.prepare labels)).Dom)
      (NativeWords.Program.uniform_halting_primrec program uniform).computablePred
      NativeInterface.primrec_inputLabels.to_comp
  exact decision.of_eq (fun input => Structure.computes_dom correct input)

/-- Under the existing fixed effective I/O, separated programs compute only
partial functions whose domains are computable. -/
theorem separated_computes_domain {degree : ℕ} [NeZero degree]
    {program : CoupledContinuation.Program degree} {function : ℕ → Part ℕ}
    (separated : NativeWords.Program.Separated program)
    (correct : Structure.Computes program function) :
    ComputablePred (fun input => (function input).Dom) :=
  uniform_computes_domain (NativeWords.Program.separated_uniform program separated) correct

/-- An undecidable computed domain requires a returned read profile coupled
to row-dependent memory motion somewhere in the table. The conclusion does
not identify reachable or behaviorally essential rows. -/
theorem undecidable_domain_not_uniform {degree : ℕ} [NeZero degree]
    {program : CoupledContinuation.Program degree} {function : ℕ → Part ℕ}
    (correct : Structure.Computes program function)
    (undecidable : ¬ ComputablePred (fun input => (function input).Dom)) :
    ¬ NativeWords.Program.UniformReadDrift program := by
  intro uniform
  exact undecidable (uniform_computes_domain uniform correct)

/-- The full native language exceeds the finite-transient fragment under the
same fixed numeric interface. -/
theorem uniform_not_computes_hardFunction {degree : ℕ} [NeZero degree]
    (program : CoupledContinuation.Program degree)
    (uniform : NativeWords.Program.UniformReadDrift program) :
    ¬ Structure.Computes program ForwardBoundary.hardFunction := by
  intro correct
  exact ForwardBoundary.hardFunction_undecidable (uniform_computes_domain uniform correct)

/-- The current universal language exceeds the separated fragment under
the same fixed numeric interface. -/
theorem separated_not_computes_hardFunction {degree : ℕ} [NeZero degree]
    (program : CoupledContinuation.Program degree)
    (separated : NativeWords.Program.Separated program) :
    ¬ Structure.Computes program ForwardBoundary.hardFunction :=
  uniform_not_computes_hardFunction program (NativeWords.Program.separated_uniform program separated)

end Monodromy.Research

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    if (`Monodromy.Research).isPrefixOf name then
      checked := checked + 1
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on unexpected axiom {dependency}"
  logInfo m!"Audited {checked} research declarations: only standard Lean axioms."
