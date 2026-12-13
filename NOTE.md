# How to detect a net gain using local lists

This note follows the [two-sided rule in the original coloring proof](https://github.com/1337isnot1337/solved-conjectures/blob/3610dad48596136a808425544d0a2054d0e772ba/results/ruzsa-uniform-progressions/coloring.md#1-choosing-positions-from-one-set-at-a-time). All sets are subsets of a common $m$-element universe. A list is a set of positions. Only the final list size is measured. We do not bound preprocessing, running time, or the size of a description of the maps.

## 1. One fixed cut

Let $m\ge3$ and let $h,t\ge1$ and $\ell\ge0$ be integers. Suppose

$$
\left(2^{t+1}m\exp(-h\ell/m)\right)^t\le e^{-2m}.
$$

Fix an integer $0\le a\le m-h$. There are maps $P_a,Q_a$ with at most $\ell$ positions in each output such that

$$
|A|\le a,\quad a+h\le|B|
\quad\Longrightarrow\quad
(B\setminus A)\cap(P_a(A)\cup Q_a(B))\ne\varnothing.
$$

**Proof.** Invoke [exists_rule](vendor/RuzsaUniformColoringSelection.lean#L659) with caps $a,m-a-h$. Feed the left rule $X=A$ and the right rule $Y=B^c$. Write their outputs as $P_a(A)$ and $Q_a(B)$. The first is disjoint from $A$, and the second is disjoint from $B^c$. If neither hits $B\setminus A$, the first lies in $B^c$ and the second lies in $A$. This simultaneous containment contradicts the rule. This proves [atCut](Directed.lean#L10).

The original proof can be consulted for its probabilistic construction by orienting the edges of a bipartite graph of lists. The step above uses the rule before its final specialization to nested sets.

## 2. A common map at every cardinality

Take $m=k^{30}$, $D=k^{25}$, $t=k^{15}$, $\ell=5k^{20}$, with integer $k\ge2$. The [upstream numerical estimate](vendor/RuzsaUniformColoringSelection.lean#L692) gives the hypothesis of §1 for $h=D$.

For each input $C$, use the union of both lists at all cuts $a=jD$ with $0\le j<k^5$. This gives a single map $T$ with output size at most $2k^5\ell=10k^{25}$. Suppose $|A|+2D\le |B|$. The cut

$$
a=D\left\lceil |A|/D\right\rceil
$$

satisfies $|A|\le a$ and $a+D\le|B|$. In particular $a\le m-D$, so this cut occurs in the union. The hit from §1 belongs to $T(A)\cup T(B)$. This is [directed](Directed.lean#L37).

As an example, represent a sign vector by its set of positive positions. A net increase in the sum of signs by $4D$ or more guarantees a selected coordinate that changes from negative to positive. Other coordinates may change in the opposite direction.

## 3. A shorter list by varying the scale

This section uses §1 at several separations. [MultiScale.lean](MultiScale.lean) proves the scale selection, an abstract estimate given the numerical hypothesis, and the explicit specialization at the end of this section. The logarithmic estimate for arbitrary $m$ is given here on paper.

**Claim.** For $m\ge3$ and $1\le D\le m$ there exists a single map with

$$
|T(C)|\le \min\left(m,112m\lceil\sqrt m\rceil/D\right)
$$

that hits $B\setminus A$ from $T(A)\cup T(B)$ whenever $|B|-|A|\ge D$. In particular the parameters of §2 allow size $O(k^{20})$ for gap $k^{25}$.

**Proof.** Put $t=\lceil\sqrt m\rceil$ and $h_0=\lceil D/2\rceil\ge D/2$. Use the scales $h=2^j h_0\le (m+1)/2$ for nonnegative integers $j$. At scale $h$, let

$$
\ell_h=\left\lceil 6mt/h\right\rceil.
$$

The log of the left side of the condition in §1 is at most $t((t+1)\log 2+\log m-6t)\le-2t^2\le-2m$, since $(t+1)\log 2\le2t$ and $\log m\le2\log t\le2t$. Preselect the rules of §1 at every admissible multiple of $h$. Both parties use the same preselection.

For input $C$ at scale $h$, retain just these lists, omitting cuts above $m-h$ and either omitting negative indices or clamping them to zero as in the Lean proof.

- Take the left list at $h\lceil |C|/h\rceil$.
- Take the three right lists at $h(\lfloor |C|/h\rfloor-i)$ for $i=1,2,3$.

The output $T(C)$ is the union of these choices across scales. If $g=|B|-|A|\ge D$, the largest scale with $2h-1\le g$ exists and satisfies $2h-1\le g\le4h-2$. Put $p=\lceil |A|/h\rceil$ and $q=\lfloor |B|/h\rfloor$. Then

$$
p+1\le q\le p+3.
$$

Indeed $ph-|A|\le h-1$ and hence $h\le |B|-ph\le4h-2$. Thus $ph$ is admissible, $A$ retains its left list, and $B$ retains the matching right list. Section 1 gives the hit. Finally $\ell_h\le7mt/h$ and the geometric sum of $1/h$ is at most $2/h_0$. Consequently the union has size at most $56mt/h_0\le112mt/D$. As a subset it also has size at most $m$.

**Explicit constant at the original parameters.** The [formal proof](MultiScale.lean#L148) halves list lengths while doubling the gaps. When $m=k^{30}$ and $D=k^{25}$, use $\ell=5k^{20}$ as in §2. At scale $h_j=2^j\lceil D/2\rceil$, take $\ell_j=\lceil 2\ell/2^j\rceil$. Since $h_j\ell_j\ge D\ell$, the very same [numerical test](vendor/RuzsaUniformColoringSelection.lean#L692) holds, with $t=k^{15}$. There are at most $k^5$ scales because $2^{k^5}\ge k^5+1$. The list size per input is therefore at most

$$
4\sum_{j< k^5}\ell_j\le 16\ell+4k^5\le 81k^{20}.
$$

This retains the gap $D$, including odd $D$. The proof handles both endpoints of every scale. Only scales at which the cut is admissible are used. It improves the list size in §2 without giving an efficient way to construct the upstream rules.

## 4. What the lists cannot estimate

Consider arbitrary even $m$ tending to infinity. A deterministic local record consists of at most $d=o(m)$ positions and their signs. The rule choosing the positions may see the whole local vector. Even if we allow separate left and right rules, the pair of records made on a single vector has at most

$$
\left(\sum_{j\le d}\binom mj 2^j\right)^2=2^{o(m)}
$$

possibilities. For $1\le d\le m/2$ the sum is bounded by $(d+1)(2em/d)^d$, which proves the estimate.

The balanced vectors number $\binom m{m/2}=2^{m-o(m)}$. One class with identical records therefore has at least $2^{m-o(m)}$ vectors. A Hamming ball of radius $m/4$ has at most $2^{H_2(1/4)m}$ vectors, where $H_2$ is binary entropy and $H_2(1/4)<1$. Choose $x,y$ in the same class at distance greater than $m/4$.

The input pairs $(x,x)$ and $(x,y)$ give the same observations, even if one reads both vectors on the union of their selected coordinates. But the first normalized inner product equals $1$, and the second equals $1-2\operatorname{dist}(x,y)/m<1/2$. No estimator using these observations alone can guarantee additive error below $1/4$ for every pair.

This obstruction concerns worst-case deterministic coordinate records. It leaves open what randomized sampling or additional arithmetic structure can accomplish. In particular, it makes no assertion about realizing sign patterns by zeros of Dirichlet $L$-functions.
