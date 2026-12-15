# A signed obstruction to estimating Goldbach correlations from progression errors

[中文证明提要](Trace.md) · [Signed construction](lean/ZwsCheckPrimeMarkTraceShadow.lean) · [Linear obstruction](lean/ZwsCheckPrimeMarkTraceLinear.lean) · [GRH premise](lean/ZwsCheckBalanceTheta.lean)

Fix the **actual** reflected prime weight on the right. Can a lower bound for the central Goldbach correlation follow just from uniform absolute errors on the left in arithmetic progressions, even if every modulus is available? For signed left weights the answer is no.

## Why we tried interpolation

In the Li–Liu problem we wanted a lower bound for the weighted count $T$ of prime pairs $m,N-m$ in $[3N/8,5N/8]$. Under global Dirichlet GRH, our [two-sided sieve estimate](lean/ZwsCheckPrimeMarkDuoTarget.lean#L40-L49) gives

$$
T=\tfrac14 N\sigma(N)-(J-G)+o(N\sigma(N)).
$$

The factor $1/4$ comes from the interval length. Our bounds still allowed the difference $J-G$ between two sieve correlations to absorb the entire main term. Could we estimate $T$ directly from prime counts in arithmetic progressions?

There was a concrete reason to try. For $N\ge 40000$, [exact residue sums for moduli up to $\sqrt N$](lean/ZwsCheckPrimeMarkGridData.lean#L45-L75) determine every weight on this interval. In particular, we can interpolate the known function $\theta(N-m)$ using residue class indicators and express $T$ as a linear combination of the left-hand prime sums.

The key question was how much the interpolation coefficients amplify errors when we replace those sums by their GRH estimates. The result below shows why taking absolute values term by term loses too much, even if we allow larger moduli.

## Statement

Assume Dirichlet GRH for all moduli, explicitly as `Global`. Write $L=\log N$, $I=[3N/8,5N/8]\cap\mathbb N$, and $\theta(m)=\mathbf1_{m\text{ prime}}\log m$.

For every sufficiently large even $N$ and every real $Z$ with $|Z|\le N\sqrt L$, there is one real sequence $w$ on $I$ for which

$$
\sum_{m\in I}w(m)\theta(N-m)=Z,
\qquad
\sup_{q\ge1,\ a\bmod q}
\left|\sum_{\substack{m\in I\\m\equiv a\pmod q}} w(m)
-\frac{|I|\mathbf1_{(a,q)=1}}{\varphi(q)}\right|
\ll \sqrt N L^{3/2}.
$$

The implied constant is uniform in $N,Z$. The error is relative to the ideal progression main terms. It does not measure distance to the exact progression sums of real primes. The same $w$ works simultaneously for all residue classes, including nonunits. Setting $Z=0$ rules out a positive lower bound from these inequalities alone.

**Linear consequence.** Suppose $\theta(N-m)$ is exactly a finite real sum of progression indicators on $I$, with coefficients $c_i$. Put $B=\sum_i |c_i|$ and let $H$ be the corresponding combination of ideal main terms. For every fixed $\varepsilon>0$, eventually for all even $N$ and every such representation,

$$
|H|+N\sqrt L \le \varepsilon\sqrt N L^2 B.
$$

Apply the representation to the two sequences with $Z=\pm N\sqrt L$. Thus substituting main terms and summing individual absolute error bounds at this scale cannot certify positivity. The coefficients, moduli and number of terms may depend on $N$.

**Scope.** Signed weights need not be supported on primes or be nonnegative. The argument leaves open methods using these constraints, cancellation between errors, or additional consequences of GRH. It neither disproves Goldbach nor settles the [Li–Liu positive-rank problem](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7462).

## Proof map

1. [Progression bound](lean/ZwsCheckPrimeMarkTraceWindow.lean) for a truncated Ramanujan model, with [coefficient cost](lean/ZwsCheckPrimeMarkTraceCost.lean).
2. [Reflected perturbation](lean/ZwsCheckPrimeMarkTraceDual.lean) and [mixed correlation](lean/ZwsCheckPrimeMarkTraceMainSize.lean). At cutoff $D=\lfloor\sqrt N/L^{3/2}\rfloor$, adding a small multiple of the reflected prime residual changes the correlation by a prescribed amount.
3. [Choice of multiplier](lean/ZwsCheckPrimeMarkTraceChoose.lean), then `trace_shadow`, `trace_below_grh` and `linear_barrier` in the two entry files above.

## Rebuild

Use Git, Elan, Python 3.11+ and a short checkout path. Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. From the repository root run

~~~sh
lake exe cache get
python -X utf8 verify.py
~~~

To reuse an existing Lake checkout with the same pinned dependencies, run `python -X utf8 verify.py --project /path/to/checkout` instead. No private objects or platform GRH binaries are needed. The script checks digests, rebuilds the complete import closure in a temporary directory, and checks the requested axiom reports. The sequential build is long. The 1,544 modules include inherited dependencies and intermediate research results. They contain 4,013 axiom reports.

Release verification used source, compiler-argument, dependency, object and log hashes for the incremental build, plus a fresh compile of the two entry modules against those dependencies. The entry reports list only `propext`, `Classical.choice` and `Quot.sound`. GRH remains a hypothesis. A fresh rebuild of all dependencies was not performed for this release.

## Context and credit

The general question of what sieve data can detect has a long history. See [Tao on the parity problem](https://terrytao.wordpress.com/2007/06/05/open-question-the-parity-problem-in-sieve-theory/) and [Ford and Maynard on prime-producing sieves](https://www.ford126.web.illinois.edu/wwwpapers/prime-producing-sieves.pdf). Their settings differ from the all-modulus signed test here. The [window spectral obstruction](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7461) concerns a different hypothesis on actual primes. No priority claim is made.

Prepared with OpenAI Codex. See [NOTICE](NOTICE) for upstream work and [sources.json](sources.json) for the import graph and Git blob IDs. Released as a research note under [Apache 2.0](LICENSE).
