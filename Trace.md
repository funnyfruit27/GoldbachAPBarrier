# 真实反射素数权重与逐模绝对误差

记 $I=[3N/8,5N/8]\cap\mathbb N,\ L=\log N,\ S=\sqrt L,\ \theta(p)=\log p$（素数处，其他位置取零）。对任意实序列 $w$ 记
$$V(w)=\sum_{p\in I} w(p)\theta(N-p),\qquad
E(w)=\sup_{q\ge1,\ a\bmod q}\left|\sum_{p\in I,\ p\equiv a\bmod q} w(p) - \frac{|I|\,\mathbf1_{(a,q)=1}}{\varphi(q)}\right|.$$

## 结论

全局 Dirichlet GRH 下，theta_all 给出 $E(\theta)\ll\sqrt N L^2$。trace_shadow 给出统一常数，使每个充分大的偶数 $N$、每个 $|Z|\le N S$，都存在一组**实的带符号权重**满足
$$V(w)=Z,\qquad E(w)\ll \sqrt N L^{3/2}=o(\sqrt N L^2).$$
同一组权重对全部正整数模数和剩余类都成立。右端为真实素数权重。左端没有非负性、素数支撑或布尔标记约束。

更具体地，若在 $I$ 上把真实的 $\theta(N-p)$ 精确写成有限和 $\sum_i c_i\mathbf1_{p\equiv a_i\bmod q_i}$，令 $H$ 为逐项用理想剩余类密度求出的主项，$B=\sum_i|c_i|$。则对任何固定 $\varepsilon>0$，在全部充分大的偶数上、对所有这种表达，
$$|H|+N\sqrt L\le\varepsilon\sqrt N L^2 B.$$
这是 linear_barrier。将 $Z$ 取成两端点并作三角估计得到。其含义是即使有任意小的固定误差常数，**精确线性插值加逐项独立绝对值界**也给不出正下界。带符号样本不满足真实素数的全部性质，不能用来反驳原题或 GRH。

## 证明要点

* 使用既有 Tune.factor 截断 Ramanujan 和 $\lambda_D$。trace_cost 给出 $\sum_{q\le D}\sum_{d\mid q}|\mathrm{weight}(q,d)|\le16D$，省去原来上界的两个对数因子。关键是 $\sum_{q\le D} c(q)/q\le4,\ \sum_{q\le D}q c(q)\le4D$，其中 $c(q)=\mu(q)^2/\varphi(q)$。两次换序应用 $\sum_{d\mid q}c(d)=q/\varphi(q)$ 和 $\sum j^{-2}\le2$，再用 $c(de)\le c(d)c(e)$。
* 精确的单模投影和尾部除数计数给出 $E(\lambda_D)\le32D+N/D$，不需 GRH。全段任意截断的混合和误差为 $16D$ 乘上真实素数的单模误差，两个截断的乘积误差为 $512XY$。参见 trace_all、trace_left_bound、trace_pair_bound。
* 取 $D=\lfloor\sqrt N/L^{3/2}\rfloor$。由混合和估计以及奇异级数上界，$|V(\lambda_D)|\ll N\sqrt L$。中央素数 $p>D$ 满足 $\lambda_D(p)=\sum_{q\le D}c(q)\le L/2+O(1)$。因此 $A=\sum_{p\in I}(\theta(p)-\lambda_D(p))\theta(p)\ge NL/32$，见 align_eventually。
* 取 $t=(Z-V(\lambda_D))/A=O(L^{-1/2})$，再取 $w(p)=\lambda_D(p)+t(\theta(N-p)-\lambda_D(N-p))$。中央区间关于 $N/2$ 对称，故 $V(w)=Z$ 且 $E(w)\le E(\lambda_D)+|t|(E(\theta)+E(\lambda_D))$，得到结论。

以上没有断言 GRH 的全部推论都不够，也没有排除利用误差相关性、真实素数的非负性、乘法结构、零点信息或上下界筛。若允许随模数或剩余类改变误差预算，也要另行检查。
