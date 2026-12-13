# Directed hits in prefix masks

[Lean module](PrefixGap.lean) · [General selection theorem](NOTE.md)

A mask has $K$ columns of height $J\ge1$. A row $a$ occupies exactly the initial segment $1,\ldots,a_i$ of each column, with $0\le a_i\le J$. For rows $a,b$ let $\Delta=\sum_i(b_i-a_i)$. A directed hit is a slot $(i,l)$ with $a_i<l\le b_i$. Individual columns may shrink.

## One-sided lists

If $\Delta>0$, the left row alone can list the first empty slot of every nonfull column. This takes at most $K$ slots. Some column grows, and its first empty slot is occupied on the right. See [firstEmpty_hit](PrefixGap.lean#L21).

For an integer guarantee $1\le D\le KJ$ the exact worst-case minimum list length for **all** left rows against **all** right rows with $\Delta\ge D$ is

$$
K-\left\lfloor\frac{D-1}{J}\right\rfloor.
$$

The Lean theorem [one_side_iff](PrefixGap.lean#L212) gives the equivalent test $(K-t)_+J<D$ for budget $t$. To see necessity, use the empty left row. The right row may fill every column unrepresented in its list. For sufficiency, fix any $\min(t,K)$ columns and use the first-empty rule there. If the list misses, these columns did not grow, so the net gain is at most $(K-t)_+J$.

In particular for $K=k^{10}$, $J=k^{20}$ and $D=k^{25}$, the minimum is $k^{10}-k^5+1$. Optimality refers to the full family of abstract prefix rows. A particular arithmetic encoding may realize fewer rows.

## Two-sided lists at a fixed relative gap

For $K=s^2$ with integer $s\ge2$ and any positive integer $r$, [prefix_lists](PrefixGap.lean#L160) gives one preassigned map for both sides with at most $r(80r+8)s$ slots per row, such that the union of their lists contains a directed hit whenever

$$
r\Delta\ge 2KJ.
$$

At each of the $r$ levels $j=1,\ldots,r$, form the column mask with $\lfloor r a_i/J\rfloor\ge j$ and likewise for $b$. The sum of the cardinality gains over the levels is at least $r\Delta/J-K\ge K$. Some level therefore gains at least $\lceil K/r\rceil$ columns. Use [dense](PrefixGap.lean#L120), which invokes the multiscale theorem with this gap, on every level. It provides at most $(80r+8)s$ columns per input per level. A listed column at level $j$ is reported at height $\lceil jJ/r\rceil$ on either side. This common height turns a gain at that level into an actual directed hit, even when the right list supplies the column.

For $K=k^{10}$, [columns_k](PrefixGap.lean#L257) specializes the bound to $r(80r+8)k^5$. A uniform lower bound $\Delta/(KJ)\ge\delta>0$ permits fixed $r=\lceil2/\delta\rceil$, giving $O_\delta(k^5)$ positions per row. This is an existence guarantee. It supplies neither an efficient construction of the underlying general lists nor an optimality theorem for two-sided lists.

## Scope

At the smaller gap $\Delta=k^{25}$ in a universe of $k^{30}$ slots, the relative gap is $k^{-5}$. Applying the two-sided estimate there would require $r\ge2k^5$. The fixed-$r$ conclusion therefore does not follow in that regime. Use the explicit one-sided rule for prefix masks and retain the [general bound](MultiScale.lean#L148) for unrestricted masks.

In particular, a witness identifies a location of net change. It does not bound the total weighted phase correlation of a selected family of zeros.
