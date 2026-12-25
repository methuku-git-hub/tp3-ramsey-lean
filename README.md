# On the Ramsey number of a tight path of length 3 versus a clique

A Lean 4 and Mathlib formalization of Theorems 1.1 and 1.2 of the manuscript
*On the Ramsey number of a tight path of length 3 versus a clique*, by
Abhishek Dhawan and Abhishek Methuku.

[Paper page and abstract](https://methuku-git-hub.github.io/papers/tight-path-ramsey/)

## Abstract of the paper

Let $r(P_s,t)$ be the least $n$ such that every red–blue colouring of
the triples of an $n$-element set gives either a red tight path $P_s$
or a blue clique of size $t$. The path consists of $s$ consecutive
triples on $s+2$ distinct vertices. In the clique every triple is blue.
Results of Phelps and Rödl [\[33\]](https://combinatorialpress.com/ars/vol21/) give $r(P_2,t)=\Theta(t^2/\log t)$.
In 2013, Cooper and Mubayi [\[14\]](https://arxiv.org/abs/1312.0813) proved that $r(P_s,t)=\Theta(t^2)$
for every fixed $s\ge4$. They asked for the order of $r(P_3,t)$, a
question later reiterated by Bohman, Mubayi and Picollelli [\[9\]](https://arxiv.org/abs/1407.7192).
We show that

$$
r(P_3,t)=\Theta(t^2/\log t),
$$

as suggested by Mattheus, Mubayi, Nie and Verstraëte [\[28\]](https://arxiv.org/abs/2409.01442).
In fact, suppose that a family of triples on $n$ vertices contains no
$P_3$. Let $d$ be the average number of triples containing a vertex.
For large $d$ we show that some set of at least $c n\sqrt{(\log d)/d}$
vertices contains no triple of the family, where $c>0$ is an absolute constant.
For a fixed 3-uniform tight tree $T$ with at least two edges,
we prove that its Ramsey number $r(T,t)$ versus a clique of size
$t$ has order $t^2/\log t$ if all edges of $T$ share a vertex.
In the remaining case, Nie [\[32\]](https://doi.org/10.1002/jgt.70054) proved that $r(T,t)$ has order $t^2$.

## Formalized results

Let $P=P_3$ be the three-edge tight path and let $r(P,t)$ be its off-diagonal
Ramsey number. The development proves

$$
r(P,t)=\Theta\left(\frac{t^2}{\log t}\right)
$$

unconditionally. It also proves the more general independence bound in
Theorem 1.2. A triple system is a family of three-element vertex subsets.
If it contains no copy of $P$ and has average degree at most $d$, then
for all sufficiently large $d$,

$$
\alpha(H)\ge c n\sqrt{\frac{\log d}{d}}
$$

for an absolute constant $c>0$. Here $n$ is the number of vertices and
$\alpha(H)$ is the largest cardinality of a set containing no edge.
All logarithms are natural.

The exact Lean statements are in [`Challenge.lean`](Challenge.lean), where
the following four declarations are specified independently.

| Declaration | Mathematical statement |
| --- | --- |
| `TP3.independence_bound_sharp` | Theorem 1.2, for every sufficiently large real $d$ and every triple system with average degree at most $d$. |
| `TP3.ramsey_upper_bound_sharp` | The upper bound of Theorem 1.1, deduced from Theorem 1.2. |
| `TP3.ramsey_lower_bound_sharp` | The lower bound of Theorem 1.1, by existence of linear triple systems with small independent sets. |
| `TP3.ramsey_sharp_order` | Theorem 1.1, expressed as two bounds on the actual least Ramsey number. |

The vertex type is `Fin n` and the red family is a finite set of finite
sets. `IsTripleSystem H` requires every edge to have size three.
`HasTightPath H` specifies five distinct vertices $a,b,c,d,e$
and the three red edges $abc,bcd,cde$. Extra red edges are permitted.
`Independent H S` says that no red edge lies in $S$. Thus a blue
clique of order $t$ is an independent set of exactly $t$ vertices.
`RamseyAt n t` is the property that every red family has a red tight
path or such a blue clique, and `tightRamsey t` is the least natural
number $n$ satisfying that property. The final proof establishes
existence and monotonicity for the sizes used in the theorem.
For Theorem 1.2 the average-degree condition is written
$3|H|\le nd$, which also covers $n=0$.

[`Solution.lean`](Solution.lean) imports the proved versions.
The Challenge's four deliberate placeholders are excluded from the Solution's
dependency closure. The tight-tree consequence stated in the paper's
abstract is outside the scope of this formalization.

## Proof structure

The upper bound uses finite sums of weights over vertex subsets.
The factors in the weights account for triples that have already been
forbidden. A midpoint inequality controls the effect of adding all the
pairs in an appropriate graph of pairs. This is the central argument that
permits the full logarithmic improvement.

| Step | Lean files |
| --- | --- |
| Finite weights and the interaction of inserted pairs | [Weight](TP3/Sharp/Weight.lean), [PairInteractions](TP3/Sharp/PairInteractions.lean), [MidpointUpper](TP3/Sharp/MidpointUpper.lean) |
| The direct midpoint inequality, including the influence of other pairs | [Influence](TP3/Sharp/Influence.lean), [MidpointGain](TP3/Sharp/MidpointGain.lean), [VertexStep](TP3/Sharp/VertexStep.lean) |
| Iteration over vertices and pairs of high codegree | [Assignment](TP3/Sharp/Assignment.lean), [PairSteps](TP3/Sharp/PairSteps.lean), [ParameterBound](TP3/Sharp/ParameterBound.lean) |
| Degree and scale estimates, and passage to average degree | [Scales](TP3/Sharp/Scales.lean), [AverageDegree](TP3/Sharp/AverageDegree.lean), [Independence](TP3/Sharp/Independence.lean) |
| Lower bound using weighted counts of linear triple systems | [LowerWeights](TP3/Sharp/LowerWeights.lean), [LowerExistence](TP3/Sharp/LowerExistence.lean), [LowerScale](TP3/Sharp/LowerScale.lean) |
| Final Ramsey bounds and the least Ramsey number | [Ramsey](TP3/Sharp/Ramsey.lean) |

The direct midpoint proof successively allows pairs by choosing one of
small conflict degree. It bounds losses of the remaining bonus factors,
using deletion estimates and a Cauchy–Schwarz inequality. The numerical
estimates use deliberately generous constants. The reduction to the
Ramsey number uses a maximum-degree bound of $3n$. The lower bound follows
from counting linear triple systems with a positive weight per selected
triple. This is equivalent to choosing the red triples in the paper's
colouring argument with several possible blue shades. The proof includes
the recolouring estimates and the choice of parameters, so the lower
bound has no assumed existence theorem from the literature.

## Building and verification

The project uses Lean `v4.35.0` and Mathlib pinned in
[`lake-manifest.json`](lake-manifest.json).

```bash
git clone https://github.com/methuku-git-hub/tp3-ramsey-lean.git
cd tp3-ramsey-lean
lake exe cache get
lake build +Challenge:olean +Solution:olean +AxiomAudit:olean
lake comparator --config comparator-sharp.json
```

The local checks are recorded in [`verification/sharp/`](verification/sharp/).
The independent Comparator run accepted all four theorem statements and
five definitions with Lean’s kernel and NanoDa. A second run also checked
the same proof export with the bundled con-ron kernel in its verified mode.
The axiom audit checks every exported `TP3` declaration in the sharp
Solution closure and only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound` occur.
The local macOS Comparator run uses `--inadvisably-no-sandbox` because
Bubblewrap is unavailable. Palomar's Linux workflow performs its own
sandboxed verification with protected checker configuration.

The earlier formalization in this repository gave
$O(t^2/\log\log t)$. Its proof was a useful source of finite-probability
and structural lemmas. Verification files at the root of `verification/`
record that earlier development. The new proof imports only the
structural and finite-probability lemmas it needs from that development.

## Sources and attribution

The mathematical source is the 24 December 2026 manuscript by
Abhishek Dhawan and Abhishek Methuku, Theorems 1.1 and 1.2, labelled
`thm:ramsey` and `thm:main`. Its LaTeX source SHA-256 is
`1f7123ddba8cdbc25355e34e9bf145acabbf1335d3d3238dec64be0b14e3f60a`.
The manuscript remains in the authors' paper project.

The question of the order for the three-edge path was asked by
[Cooper and Mubayi](https://arxiv.org/abs/1312.0813), later reiterated by
[Bohman, Mubayi and Picollelli](https://arxiv.org/abs/1407.7192).
[Mattheus, Mubayi, Nie and Verstraëte](https://arxiv.org/abs/2409.01442)
suggested the full asymptotic order and the independence-number approach.
The lower bound for linear triple systems is classical
([Phelps and Rödl, 1986](https://combinatorialpress.com/ars/vol21/)).
The proof here verifies both directions from the definitions and
establishes the independence bound for arbitrary path-free triple systems.

The initial generic finite-law infrastructure adapted from the
[locally Ramsey project](https://github.com/methuku-git-hub/locally-ramsey-lean)
is now in [`TP3/CoreFiniteProbability.lean`](TP3/CoreFiniteProbability.lean).
The reused source had SHA-256
`77b70967a9c2bec0bb1ff4953b1e7287433078aa0d71ff151fb60bb9538c2403`.

Abhishek Methuku is the formalization author and responsible maintainer.
OpenAI Codex developed and checked the Lean proofs under his direction.
Independent human review of the formalization has yet to be recorded.

## License

The repository uses [Apache 2.0](LICENSE). See
[`formalization.yaml`](formalization.yaml) for provenance and scope and
[`comparator-sharp.json`](comparator-sharp.json) for the comparison targets.
