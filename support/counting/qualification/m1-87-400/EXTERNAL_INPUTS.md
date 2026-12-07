# Primary inputs

## E01 — Primitive Thue bound

Stewart, *On the number of solutions of polynomial congruences and Thue equations*, JAMS 4 (1991), pp. 793–835, Theorem 1 and its full-divisor specialization on printed pp. 795–796. For an integral content-one separable binary form of full affine degree $r\ge3$, and signed integer $h\ne0$, the number of coprime signed solutions at level $h$ is at most $2800r^{1+\omega(|h|)}$. The source explicitly specializes to $g=|h|$. Its bound for $G$ makes condition (8) hold for every $e>0$, and the factor $1+1/(8er)$ tends to 1. Reducible separable forms are allowed. The bound is applied only after dividing content and removing repeated factors or selecting a separable primitive factor at a nonzero divisor level. Low degrees use the separate factor dispatch in the published supplier. The mixed-fibre cubic at level 2 can be put in full affine degree by a unimodular change of basis. [Stewart, pp. 795–796](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s0894-0347-1991-1119199-x_0.pdf#page=3)

## E02 — Signed quadratic-field average

Bhargava, Shankar and Tsimerman, *On the Davenport–Heilbronn theorems and second order terms*, Invent. Math. 193 (2013), Theorems 2 and 4. Theorem 2 gives the sum of $|\mathrm{Cl}(D)[3]|$ over fundamental discriminants $0<D<Y$ as $4/3$ times their number plus $o(Y)$, and over $-Y<D<0$ as 2 times their number plus $o(Y)$. Theorem 4 gives a secondary term, unnecessary here. Both sums are $O(Y)$. M1.09 uses the complete range of distinct signed field discriminants with $|D|\le8E$, treating $\mathbb Q\times\mathbb Q$ separately. This pays the large-skew $(2,2)$ boxes before the six- and seven-root support filters. [Bhargava–Shankar–Tsimerman, Theorems 2 and 4](https://arxiv.org/pdf/1005.0672)

<a id="e03-mixed-character-sum"></a>

## E03 — Mixed character sum

For an odd prime $p$ and a squarefree nonconstant $J\in\mathbb F_p[t]$ of bounded degree, the needed bound is
$$
\left|\sum_{t\in\mathbb F_p}\chi(J(t))\exp(2\pi i k t/p)\right|\ll_{\deg J}\sqrt p
\qquad(k\in\mathbb F_p).
$$
For $k\ne0$ use Bombieri, *On exponential sums in finite fields*, Amer. J. Math. 88 (1966), Theorem 6, or the smooth version Theorem 5. On the smooth completion of $y^2=J(t)$, the degree-two function $t$ has at least one pole and each pole has order 1 or 2. Thus $kt$ is not an Artin–Schreier difference over the algebraic closure, since any pole of such a difference has order divisible by $p$. The curve is geometrically integral by the odd valuation at a root of $J$, smooth on the affine chart, and has genus bounded by its degree. Bombieri's Theorem 5 bounds the sum on the complement of the poles by $(2g-2+\#\text{geometric poles}+\deg(kt)_\infty)\sqrt p$. The affine sum is the claimed sum because the number above $t$ is $1+\chi(J(t))$ and the additive sum of the constant 1 vanishes. For $k=0$, Hasse–Weil on this same curve and the at most two points at infinity give $O_{\deg J}(\sqrt p)$. Multiplicative scalar twists preserve the bound and the primes lost to even-multiplicity factors only change the completed sum at boundedly many residues. [Bombieri primary text, Theorems 5–6, Russian translation](https://www.mathnet.ru/eng/mat462) · [Weil, *Numbers of solutions of equations in finite fields*](https://doi.org/10.1090/S0002-9904-1949-09219-4)

The sieve also uses the prime number theorem for a dyadic panel, and the determinant argument uses Bertrand's postulate for a bounded source-wise list. The two prime supplies have distinct roles and different exclusions. The prime theorem and character estimate enter the top-8 route only.
