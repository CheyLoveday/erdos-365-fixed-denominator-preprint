# Reducing the biquadratic residual to eight nearby roots

The existing six-sheet count extends to **at most seven sheets** on the
original exact $(2,2)$ assignment. For one assigned seed, count roots with
multiplicity in the disk of radius $2x^{-1/12000}$ about its normalized
angular coordinate. When that count is at most seven, the following bounds
hold with the prior interval and finite-cover estimates as inputs.

| Population | Bound |
| --- | --- |
| All such $(2,2)$ starts across the residual boxes | $O_\varepsilon(X^{19999/100000+\varepsilon})$ |
| Such occurrences crowded at $\rho=792193/3973536$ in $0.3998\le\psi\le0.438$ | $O_\varepsilon(x^{m-11/200+\varepsilon})$, giving $O_\varepsilon(x^{1/8+\varepsilon})$ at balance |

For the eight-root sector there are three additional constraints. The seven
largest proximity exponents carry total mass at least $1-o(1)$. The missing
endpoint-adjacent coefficients save one height exponent in the root-pair
budget, including for repeated factors. A quadratic relation among cusp
coefficients rules out certain separated clusters. The unrestricted
sub-$1/5$ estimate remains open. [Prior interval estimates](interval-occupancy-v1.md)
· [Finite-cover input](multisheet-integration-v1.md).

## The first normal derivative

Use the original $n=b^3u^2$, $n+1=d^3v^2$ and the same geometrically
integral assigned factor and interval. Write $A=B/E$, $R=\sqrt A$, $S=(b/d)/A$,
$T=(v/u)/A^{3/2}$, and $w=\sqrt S$. In the original orientation,
$T=w^3\sqrt{1+1/n}$. In the reciprocal orientation the signed normal
parameter also has size $O(x^{-1})$. Define

$$
P(w)=\Phi(w^2,w^3)=\sum_{e\in\mathcal E} a_e w^e,\qquad
\mathcal E=\{0,2,3,4,5,6,7,8,10\},\qquad
J(w)=\Phi_T(w^2,w^3).
$$

The normalized coefficient norm of $P$ is one. Let $j_e$ denote the
vertical monomial degree at exponent $e=2i+3j_e$ and put
$\mathcal D=w\,d/dw$. Interpolate $C(e)=j_e$ on the nine powers. The
identity $j_{10-e}=2-j_e$ gives $C(10-U)=2-C(U)$, so $C$ has degree at
most seven. Its coefficient of $U^7$ is $-1/448$. For example, with
$L_e=\prod_{f\in\mathcal E,\ f\ne e}(e-f)$ this coefficient equals
$\sum_e e j_e/L_e$ by interpolation of $U C(U)$. Thus

$$
w^3J(w)=C(\mathcal D)P(w).
$$

Interpolate $D(e)=\binom{j_e}{2}$ by a polynomial of degree at most eight.
At every actual source, with $\xi=T/w^3-1=O(x^{-1})$, there is the exact
identity

$$
0=P(w)+\xi C(\mathcal D)P(w)+\xi^2 D(\mathcal D)P(w).
$$

The two terms have different normal scales. For the roots of $P$, with
multiplicity, order the proximity exponents $t_i$ as in the interval
argument and pad with zeros if needed. When $P(w)\ne0$, division and the
product rule bound an angular derivative of order $j$ divided by $P(w)$
by $O(x^{t_1+\cdots+t_j})$. The positive compact range of $w$ and fixed
degree control the constants. Hence either the leading seven exponents
sum to at least $1-o(1)$ or the leading eight sum to at least $2-o(1)$.
The second option also implies the first. When $P(w)=0$, at least one
exponent is infinite and the seven-exponent conclusion holds.

When there are eight nearby roots and a fixed positive gap between
$t_7$ and $t_8$, the seventh derivative has a unique leading product
of offsets. The eighth-nearest root contributes its offset and the two
outer roots contribute bounded factors bounded away from zero, as shown
below. Lower derivatives retain another nearby offset. Thus here
$|J(w)|\asymp x^{-t_8}$. For $t_8\le1-\eta$ with fixed $\eta>0$,
the first normal term dominates the second. The exact source equation
then gives $\sum_{i=1}^7t_i=1+o(1)$.

## The seven-sheet count

Suppose $y$ is in the positive compact angular range and $P$ has seven
roots in $|w-y|\le r$. Factor $P=W_7 V$ using those roots in the monic
factor $W_7$. Monic division bounds the coefficients of $V$ uniformly.
For $0\le j\le6$, the ordinary derivative satisfies
$P^{(j)}(y)=O(r^{7-j})$. If $|J(y)|=O(r)$, the nonzero leading
coefficient of $C$ and $y\asymp1$ imply $P^{(7)}(y)=O(r)$. The product
rule gives $V(y)=O(r)$.

There is a uniform lower bound for $|V'(y)|$ for sufficiently small $r$.
In any limit as $r\to0$, the eight vanishing angular jets force the
normalized polynomial into the one-dimensional kernel spanned by

$$
P_{\ast,y}(w)=(w-y)^8(w^2+8yw+y^2).
$$

This polynomial has the required support. The kernel dimension follows
from the Vandermonde matrix of the first eight Euler jets on the nine
distinct powers at $y>0$. The coefficient norm remains one in the limit,
so the limiting $V$ is a nonzero scalar times
$(w-y)(w^2+8yw+y^2)$, whose derivative at $y$ is $10y^2$.
Compactness gives the uniform lower bound. On a circle of radius a
sufficiently large constant times $r$, Rouché against $V'(y)(w-y)$
gives an additional zero. This argument counts multiplicity even when
the extra zero is already among the roots of $W_7$. The polynomial
$(w-1)^7(7w+1)$ shows the role of the normal derivative. Its eighth
root is $-1/7$ and its vertical partial at contact is $-90$.

Take $\delta_0=1/12000$ and the smaller disk with radius exponent
$\delta_1=9/100000$. The prior bound pays $H\ge x$. The prior
low-height bound pays $H\le x^{57/500}$ below $\rho$ across the
residual boxes. In $0.3998\le\psi\le0.438$ the root certificate at
height exponent $57/500$ gives the stronger $m-11/200$ occurrence
bound for this low-height branch. In the remaining height range
$\kappa=\log_x H$ satisfies

$$
\tau=199/1000-1/5+3\kappa/25 \ \ge\ 317/25000>\delta_1 .
$$

If the prior regularity guard holds at any assigned point, the
whole occurrence is already paid. Otherwise at every assigned point
$|J(y)|\ll x^{-\tau}+x^{-1}$ by transferring the vertical partial
from the source to the cusp.

At a seed with at most seven roots in the original disk, seven roots
inside radius $2x^{-\delta_1}$ would give eight roots inside
$O(x^{-\delta_1})$, eventually contained in the original disk. Thus the
remaining seed has at most six roots at $\delta_1$. The six-sheet proof
still uses $\lambda=1/1000$ because $10\delta_1=9/10000<\lambda$ and
$\delta_1<m$. All its determinant, height and catalogue margins then
apply with the original assignment. This proves both estimates in the
table. [Regularity threshold](interval-occupancy-v1.md#derivatives-through-the-height-range)
· [Six-sheet budgets](multisheet-integration-v1.md#primitive-height-and-the-six-sheet-counts).

## The discriminant gains a height factor

Let $f=\pm\prod_g g^{e_g}\in\mathbb Z[w]$ be primitive of degree $D_0\ge2$,
with primitive irreducible factors. Assume the constant and leading
coefficients $c_0,c_{D_0}$ are nonzero, and the coefficients of $w$ and
$w^{D_0-1}$ vanish. Define the positive integer

$$
Z=\prod_g|\operatorname{Disc}(g)|^{e_g^2}
   \prod_{g<h}|\operatorname{Res}(g,h)|^{2e_ge_h},
$$

where linear discriminants have value one. Then $|c_0c_{D_0}|$ divides
$\operatorname{lcm}(1,\ldots,D_0)^{2D_0}Z$. In the squarefree case
$|c_0c_{D_0}|$ divides $Z$.

For the proof, fix a prime $p$. Write the distinct roots with exponents
$e_i$ and valuations $v_i=v_p(\alpha_i)$ in a $p$-adic algebraic closure.
The nonarchimedean Gauss norm of each primitive factor is one. From the
product formulas for resultants and discriminants, the valuation of $Z$
is therefore twice the sum of

$$
e_i e_j\bigl(v_p(\alpha_i-\alpha_j)-\min(0,v_i)-\min(0,v_j)\bigr)
$$

over distinct pairs. Each summand is nonnegative. With both $v_i,v_j>0$
it is at least $e_i e_j\min(v_i,v_j)$, and with both negative it is at
least $e_i e_j\min(-v_i,-v_j)$. The same Gauss norm identity gives
$v_p(c_0)=\sum_{v_i>0}e_i v_i$ and
$v_p(c_{D_0})=\sum_{v_i<0}e_i(-v_i)$.

The missing first coefficient gives $\sum_i e_i/\alpha_i=0$. Put
$L=v_p(\operatorname{lcm}(1,\ldots,D_0))$. If the largest positive
valuation is more than $L$, the second largest is at least the first
minus $L$. Otherwise one reciprocal summand would have uniquely
smallest valuation. For the two largest positive valuations $v_1\ge v_2$,
use $2e_1e_2v_2\ge(e_1+e_2)v_2$. Charge every other positive valuation
to its pair with the first root. Twice the positive-pair sum is at least
$v_p(c_0)-D_0L$. This also holds if all positive valuations are at most
$L$. The missing penultimate coefficient gives $\sum_i e_i\alpha_i=0$,
so the same bound holds for the negative-pair sum and $c_{D_0}$.
This proves the assertion prime by prime. When all multiplicities are
one the argument takes $L=0$.

Apply the lemma to the primitive integral cusp polynomial
$f(w)=F(w^2,w^3)$ in an eight-root cluster at the assigned seed. The
same jet compactness used above makes the normalized endpoint
coefficients of $P$ bounded below. The remaining two roots approach
$(-4\pm\sqrt{15})y$ in the contact limit, so they stay a fixed distance
from the positive cluster and are simple. Since $f(Rw)=H R^5 P(w)$,
the unscaled coefficients satisfy $|c_0c_{10}|\gg H^2$.

Orient so $A=x^\sigma\ge1$. For each factor let
$\nu_g=\log_x(\mathcal M(g(R\cdot))/R^{d_g})\ge0$, with $d_g=\deg g$.
The root-pair budget on the normalized roots is

$$
\begin{aligned}
\mathcal B &=\sum_{i<j}e_i e_j\min(t_i,t_j)\\
&\le (9-e_*)\kappa
 -\frac{\sigma}{4}\left(\sum_i e_i^2-10e_*\right)
 -\sum_g e_g(e_g-e_*)\nu_g+o(1)
 \ \le\ 8\kappa+o(1),\qquad e_*=\min_i e_i.
\end{aligned}
$$

Indeed, the square of the normalized root-pair product, with weights
$e_i e_j$, is
$Z R^{100-\sum_i e_i^2}\prod_g\mathcal M(g(R\cdot))^{-2e_g(10-e_g)}$.
Use $Z\gg H^2$ and the triangle bound from the seed. Substitution of
$\sum_g e_g\nu_g\le\kappa-5\sigma/2+o(1)$ yields the displayed inequality.

For eight distinct nearby roots, $\mathcal B\ge28t_8$. With
$\Delta=t_1-t_8$, write $t_i=t_8+d_i$ for $i\le7$. Another lower bound is

$$
\mathcal B\ge 4\sum_{i=1}^7 t_i+\sum_{i=1}^7(i-5)d_i
\ge4-10\Delta-o(1).
$$

At exact balance the existing height ceiling for a crowded eight-sheet
occurrence at $\rho$ is less than $0.4464$. Such an occurrence is
therefore light when a seed has eight distinct nearby roots with
$t_8\ge0.128$ or $\Delta\le0.04$. Across the residual boxes, the
ceiling $0.52$ at $\theta=19999/100000$ makes the sector with
$t_8\ge0.149$ light. The previous abstract tuple $t_i=0.13$ for eight
simple roots and $\kappa=0.41$ fails both the new pair and normal-mass
tests. [Prior height ceilings and control](multisheet-integration-v1.md#seven-and-eight-nearby-roots).

## A quadratic relation for the eight-root cluster

The following integer uses the unscaled coefficients of $f$.

$$
I=22400c_0c_{10}-640c_2c_8+140c_3c_7-64c_4c_6+25c_5^2.
$$

Let $d_j^\prime=\sum_{i=9-j}^8t_i$ be the mass of the $j$ farthest
of the eight nearby roots, including multiplicity, and $d_0^\prime=0$.
Then $|I|\ll H^2x^{-2d_4^\prime}$. If $t_5$ is finite and $t_4\ge t_5+\eta_0$ for a fixed $\eta_0>0$,
there is a matching lower bound.
Consequently no such separated cluster has
$d_4^\prime\ge\kappa+\eta$ for a fixed $\eta>0$ and sufficiently large $x$.

To see the upper bound, interpolate a degree-eight polynomial
$Q(U)=\sum_j q_j U^j$ from $Q(e)=L_e a_e y^e$. The Euler jet of order
$8-j$ is $O(x^{-d_j^\prime})$ by differentiating the cluster factors.
Since $\sum_e e^s/L_e=0$ for $s<8$ and is one for $s=8$, descending
substitution gives $q_j=O(x^{-d_j^\prime})$.
On the five knots $u=(e-5)^2$ for $e\le5$ in $\mathcal E$ take the
fourth divided difference of $Q(5+\sqrt u)Q(5-\sqrt u)$, an even
product in $\sqrt u$. It is $36y^{10}I/H^2$ by the exact coefficient
weights. Each surviving term $q_jq_\ell$ has $j+\ell\ge8$.
Convexity of $d_j^\prime$ gives $d_j^\prime+d_\ell^\prime\ge2d_4^\prime$.

With a positive gap between $t_4$ and $t_5$, the product of the four
farthest offsets dominates the fourth derivative of the local
degree-eight factor. The outside factor is bounded away from zero,
and the lower-order derivative terms carry at least one extra nearby
offset. Thus the fourth Euler jet, and hence $q_4$, has magnitude
$\asymp x^{-d_4^\prime}$. All other pairs with $j+\ell=8$ lose the
gap $t_4-t_5$ in their exponent, while pairs with $j+\ell>8$ lose
at least the smallest proximity exponent. The fourth divided
difference of the $q_4^2$ term is exactly $q_4^2$. This proves
the lower bound and makes the integer contradiction explicit.

## Remaining arithmetic

At balance, the ordered positive exponents
$(0.175,0.170,0.165,0.154,0.138,0.113,0.085,0.080)$ for simple
roots, with two outer exponents zero and $\kappa=0.43$, satisfy the new mass and
pair budgets. Their first seven sum to one, their pair cost is
$3.149<8\kappa$, and their four farthest have mass $0.416<\kappa$.
They also satisfy the encoded angular-moment inequalities and the height
ceiling. This control concerns the scalar inequalities. Polynomial
and canonical integer realization are separate obligations.

The smaller-disk variation also leaves this tuple. By the normal
derivative identity, on a circle separated from all root radii
one can use a normal loss just above
$\sum_{i\le7}\min(\delta,t_i)$, where the radius scale is $x^{-\delta}$.
The second normal term requires at most half the corresponding
eight-root sum, which is smaller. For $1\le k<8$, a disk
retaining only $k$ roots in the tuple requires
$\delta\ge t_{k+1}-o(1)$. At exact balance the large-rectangle
height bound is bounded below by
$8/5-8[(\theta-m-10^{-6})+(1-\lambda)/k]$. This follows from
$W_k\le(1-\lambda)\binom h2/k$ and
$\ell\le h^2/16$ when this expression is positive. Even at the
least permitted loss, each such bound exceeds $0.43$.
The loss reaches one for the test with zero enclosed roots.

The next missing count is for actual crowded eight-root occurrences
obeying these constraints, beyond the existing exact-contact cases.
Failures of the higher-bidegree guards also remain open. The
[exact standard-library checker](check_eight_root_reduction.py)
checks the contact identities, exponent margins and controls,
including a repeated-factor example where the small-prime correction
is essential. The written arguments supply the analytic and
arithmetic steps. Independent mathematical review and Lean
verification are outstanding.
