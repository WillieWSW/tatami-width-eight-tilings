# 原论文与 Lean 命题对照

以下名称位于 Mathar 命名空间。几何对象固定棋盘坐标，旋转砖是允许的，两块同形砖互换标签只给出同一个集合。

| 原命题或对象 | Lean 定义或定理 | 对应关系 |
|---|---|---|
| 8×n 棋盘、两种朝向、铺满且无重叠 | Shape、Rect、Exact、Tatami、tilings | 每个棋盘格有唯一的所属砖。所有砖完全位于边界内。 |
| 四砖交点 | Meeting、meeting_iff_four_corners | 同一内点周围的四个格子有不同的所属砖，当且仅当四块砖的角在此相遇。 |
| 铺法与列序列 | geometryEquiv、tatamiEquiv | 双射的两端分别为无序的精确覆盖与逐列排列，适用于任意板长。 |
| 无交点时的强制延拓 | next_iff、seedEquiv | 列状态的所有后继都已检查，再由归纳和双射计数。 |
| Mathar 猜想 24，原文式（50） | mathar_count、mathar_compressed、mathar_generating_function | 正长度计数及有理形式幂级数。空棋盘另计 1。Series 中变量按实际板长 n 计，论文压缩变量 x 对应其三次方。 |
| 最小周期 | period_minimal | 正长度计数列。 |
| 恰有 t 个交点 | meetingCount_path、marked_ways | 不同格点分开计数，每个交点恰计一次。 |
| 七状态转移矩阵及边界 | seven_transfer、boardWeight_coeff | 通用交换半环上的矩阵乘法，再取多项式系数得到几何铺法数。 |
| 二元生成函数 | markedSeries_coeff、bivariate_inverse_formula、left_inverse、right_inverse | 同时记录板长和交点数，显式证明形式幂级数矩阵逆的两侧等式。 |
| 固定交点数推广 | physical_newton、highest_positive、fixed_meetings | 每个 t≥0、1≤r≤12 都有有理系数多项式，所有 q≥0 上的取值为 T_t(3(12q+r))，次数恰为 t。 |
| 恰有一个交点、交点数不限 | Special.one_meeting_series、Special.unrestricted_series | 用有理分子证书和形式幂级数递推解的唯一性证明两个闭式。 |

形式化证明使用有向列状态独立推导结论。论文按完整竖直切口分段所写的每个中间引理，以及文中列出的每项手工矩阵计算，未逐行翻译。

## 棋盘对称类

在正长度棋盘上，Symmetry.congruent 对逐列几何表示实施两个可独立选择的坐标反射。左右反射把列 i 送到 k−i（长度为 k+1），并把砖在该列的剩余宽度 d 变成 w+1−d。上下反射颠倒列内从下往上的砖序。mirrorBand_geometry 证明了长度变换并保持砖形。equivalent_iff 证明这个关系恰为分类函数取值相等。symmetry_count 对商类型取基数，给出 3 整除 n 的指示函数加 12 整除 n 的指示函数。在可铺的正长度上，这就是论文的 1+[4 整除 m]。
