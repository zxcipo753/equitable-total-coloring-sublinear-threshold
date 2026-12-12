# Equitable total coloring with a sublinear additive term

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
December 12, 2026 · [Correspondence](mailto:qianpeng@student.unimelb.edu.au) · [Repository](https://github.com/zxcipo753/equitable-total-coloring-sublinear-threshold) · MIT license

[The manuscript](main.tex) gives self-contained analytic proofs of Theorems 1–2 and Proposition 3. The [standalone verifier](verify.py) checks finite examples, numerical inequalities and a small-graph census.

## Results

For a finite simple graph with $n$ vertices, $m$ edges and maximum degree $D$, an equitable total coloring balances the combined numbers of vertices and edges of each color to within one. Empty classes are allowed. The threshold is the least positive palette size from which every larger size also works.

**Theorem 1.** If the vertices admit a proper coloring with $b\ge 1$ colors, every positive integer

$$
k\ge\min\left\{2D+1,\ \max\{n,D+2\},\ D+128\lceil\sqrt D\rceil,\ D+260+12b\right\}
$$

admits an equitable total coloring. The two new degree estimates give thresholds of $D+O(\sqrt D)$ for general graphs and $D+O(1)$ for classes of bounded chromatic number. No ordinary total coloring is assumed. The order bound $\max\{n,D+2\}$ follows from the cone construction used by [Ma and Ma](https://doi.org/10.4236/ojapps.2012.24B023).

**Theorem 2.** Every bipartite graph admits all $k\ge D+3$. At $k=D+2$, let the shore sizes be $u\le v$ and put $s=\lfloor(m+n)/k\rfloor$. It suffices that $u\ge s$, that the smaller shore has maximum degree below $D$, that $u\le 3$, or that the reserved-color inequalities of Section 6.2 hold with one reserved color. This covers $v-u\le 1$, all regular bipartite graphs and all complete bipartite graphs.

**Proposition 3.** H.-L. Fu (1994) exhibited an eleven-vertex graph with ordinary and equitable minima $(7,8)$. It is $K_{5,6}$ with a perfect matching added inside the six-vertex shore, as shown in [Sasaki’s thesis (2013, p. 56, Fig. 4.1)](https://pesc.coppe.ufrj.br/uploadfile/1384267289.pdf#page=69).

Section 7 varies the matching size $j$ inside the larger shore of $K_{d-1,d}$, for $d\ge 2$ and $0\le j\le\lfloor d/2\rfloor$. A short count shows that every optimal total coloring has one class of size $d-1+j$ and $d$ classes of size $d$. The ordinary minimum is $d+1$, and the equitable minimum is strictly larger exactly when $j\ge 3$. For Fu’s graph, $(d,j)=(6,3)$, the section gives an explicit matrix certifying an equitable eight-coloring.

**Two-color exchanges.** A three-leaf star blocks a transfer along a path containing a private edge. On a connected five-vertex graph at $k=D+2$, no single full component switch strictly reduces the sum of squared class sizes. A neutral switch followed by a strict improvement equalizes the classes.

## Exact census

[Yin, Li, Dai and Hu (2015)](https://www.joca.cn/EN/10.11772/j.issn.1001-9081.2015.08.2140) studied connected simple graphs through order eight using a heuristic. The exact census includes disconnected graphs, checks that the labeled counts sum to $2^{\binom n2}$ at each order, and certifies every negative decision by exhaustive search or a counting argument.

The ordinary and equitable minima coincide for all 13,598 nonisomorphic simple graphs of orders one through eight. Type 1 and Type 2 mean ordinary minima $D+1$ and $D+2$, respectively.

| Orders | Graphs | Type 1 | Type 2 | Strict gaps |
| --- | ---: | ---: | ---: | ---: |
| 1 through 7 | 1,252 | 1,202 | 50 | 0 |
| 8 | 12,346 | 12,279 | 67 | 0 |

Full mode checks 5,387 equitable witnesses through order seven for $D+2\le k\le\max\{D+2,2D+1\}$. The order-eight census concerns only the minima. Orders nine and ten remain outside the census.

The program independently searches for both minima $(4,5)$ on the first graph in [Shimizu’s cubic collection](https://github.com/yygotm/equitable-total-cubic-16). For Fu’s graph it checks the numerical forcing constraints and both explicit colorings. The exclusion of every equitable seven-coloring follows from Proposition 3. Both modes check 188 Newton-basis coefficients and 33 negative controls.

## Reproduction

Use Python 3.9 or newer with the standard library. Run these commands from the repository root.

```sh
python3 -W error -I -B verify.py --mode fast
python3 -W error -I -B verify.py --mode full
```

Fast mode covers the census through order seven and checks $D+2$ on those graphs. Full mode adds order eight, the entire witness range above and further construction tests. Each successful run prints one JSON object with `"status":"PASS"`. The SHA-256 digests cover standard output including its final newline.

| Mode | SHA-256 |
| --- | --- |
| fast | `8175176dd0b437e8e11b0124fefd7a7d2e1ca038990279344fef84098417c7be` |
| full | `232e3c28b81eaafddbd936919af87546d0e8a9b29c8b04e941e89f1e034630d7` |

To compile the manuscript, run `tectonic main.tex`. The bibliography is included in the source.

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
