# On the Ramsey number of a tight path of length 3 versus a clique

This repository contains a Lean 4 and Mathlib formalization of Theorems 1.1
and 1.2 of *On the Ramsey number of a tight path of length 3 versus a clique*,
by Abhishek Dhawan and Abhishek Methuku. The formal targets are
`TP3.ramsey_sharp_order` and `TP3.independence_bound_sharp`, together with
the individual upper and lower Ramsey bounds.

[Paper page and abstract](https://methuku-git-hub.github.io/papers/tight-path-ramsey/) · [Palomar registry entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000122&version=1)

## The mathematical statement

A triple system is a family of three-element subsets of a vertex set. Let
$P=P_3$ be the tight path with edges $abc,bcd,cde$ on five distinct vertices.
A copy of $P$ is allowed to have additional edges on its vertices. The Ramsey
number $r(P,t)$ is the least $n$ such that every red–blue colouring of the
triples on $n$ vertices gives a red copy of $P$ or a set of $t$ vertices all
of whose triples are blue.

**Theorem 1.1.** For the three-edge 3-uniform tight path $P$,

$$
r(P,t)=\Theta\left(\frac{t^2}{\log t}\right).
$$

A set is independent in a triple system when it contains no edge.
The independence number $\alpha(H)$ is the largest cardinality of such
a set. The upper bound follows from the more general result below.

**Theorem 1.2.** There is an absolute constant $c>0$ such that, for every
sufficiently large $d$, every $P$-free triple system $H$ on $n$ vertices
with average degree at most $d$ satisfies

$$
\alpha(H)\ge c n\sqrt{\frac{\log d}{d}}.
$$

Both theorems are formalized unconditionally. All logarithms are natural.

### Exact Lean statements

The declarations below occur inside the `TP3` namespace in
[`Challenge.lean`](Challenge.lean). The vertex set is `Fin n`, and
the red triple system is a finite family of finite vertex subsets.

[`IsTripleSystem`](Challenge.lean#L33) requires every edge to have
cardinality three, [`HasTightPath`](Challenge.lean#L38) specifies the
three red edges and five distinct vertices, and
[`Independent`](Challenge.lean#L43) expresses the absence of red edges
in the selected set.

```lean
def IsTripleSystem (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, e.card = 3

def HasTightPath (H : Finset (Finset V)) : Prop :=
  ∃ a b c d e : V, [a, b, c, d, e].Pairwise (· ≠ ·) ∧
    {a, b, c} ∈ H ∧ {b, c, d} ∈ H ∧ {c, d, e} ∈ H

def Independent (H : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ e ∈ H, ¬ e ⊆ S
```

The finite Ramsey property [`RamseyAt`](Challenge.lean#L51) quantifies
over every red family. The least natural number
[`tightRamsey`](Challenge.lean#L56) represents $r(P,t)$.

```lean
def RamseyAt (n t : ℕ) : Prop :=
  ∀ H : Finset (Finset (Fin n)), IsTripleSystem H →
    HasTightPath H ∨ ∃ S : Finset (Fin n), S.card = t ∧ Independent H S

def tightRamsey (t : ℕ) : ℕ := sInf {n : ℕ | RamseyAt n t}
```

**Theorem 1.1.** [`ramsey_sharp_order`](Challenge.lean#L79) gives the
two bounds on the actual least Ramsey number.

```lean
theorem ramsey_sharp_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ t₀ : ℕ, 3 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t →
        c*(t:ℝ)^2/Real.log (t:ℝ) ≤ (tightRamsey t:ℝ) ∧
        (tightRamsey t:ℝ) ≤ C*(t:ℝ)^2/Real.log (t:ℝ)
```

**Theorem 1.2.** [`independence_bound_sharp`](Challenge.lean#L58)
states the existence of an independent set of the required size. For
$n>0$, the average degree of a triple system with $|H|$ edges is $3|H|/n$.
The hypothesis $3|H|\le nd$ also covers the empty vertex set.

```lean
theorem independence_bound_sharp :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℝ, 1 < d₀ ∧
      ∀ (n : ℕ) (d : ℝ), d₀ ≤ d →
        ∀ H : Finset (Finset (Fin n)), IsTripleSystem H → ¬ HasTightPath H →
          3*(H.card:ℝ) ≤ (n:ℝ)*d →
          ∃ S : Finset (Fin n), Independent H S ∧
            c*(n:ℝ)*Real.sqrt (Real.log d/d) ≤ S.card
```

The two separate bounds in Theorem 1.1 are also compared.
[`ramsey_upper_bound_sharp`](Challenge.lean#L67) gives a size $N$ with
the Ramsey property and [`ramsey_lower_bound_sharp`](Challenge.lean#L73)
gives a size $N$ at which the Ramsey property fails.

```lean
theorem ramsey_upper_bound_sharp :
    ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℕ, 3 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t →
        ∃ N : ℕ, (N : ℝ) ≤ C * (t : ℝ) ^ 2 / Real.log (t : ℝ) ∧ RamseyAt N t

theorem ramsey_lower_bound_sharp :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, 3 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t →
        ∃ N : ℕ, c*(t:ℝ)^2/Real.log (t:ℝ) ≤ N ∧ ¬ RamseyAt N t
```

The proofs establish existence of the Ramsey number for all sufficiently
large $t$, and monotonicity of the Ramsey property in the number of vertices.
The two witnesses therefore imply the estimate for `tightRamsey t`.

### Proof entry point and dependencies

[`Challenge.lean`](Challenge.lean) states the four targets independently,
with intentional placeholders for Comparator.
[`Solution.lean`](Solution.lean) imports their proved versions through
[`TP3/Sharp/Ramsey.lean`](TP3/Sharp/Ramsey.lean).

Theorem 1.2 is proved in
[`TP3/Sharp/Independence.lean`](TP3/Sharp/Independence.lean#L14).
The [upper bound proof](TP3/Sharp/Ramsey.lean#L23) uses it through
[`Sharp.independence_n`](TP3/Sharp/Independence.lean#L30) and a proved
maximum-degree estimate for path-free systems.
The [lower bound proof](TP3/Sharp/Ramsey.lean#L99) uses a separately
proved construction of linear triple systems in
[`Sharp.lower_witness`](TP3/Sharp/LowerScale.lean#L127).
Finally, [`ramsey_sharp_order`](TP3/Sharp/Ramsey.lean#L154) combines
these two bounds with [monotonicity](TP3/Sharp/Ramsey.lean#L115).

All supporting results needed for these proofs are proved in Lean.
The main steps and their source files are as follows.

| Step | Lean files |
| --- | --- |
| Structural properties of path-free triple systems and degree estimates | [CoreStructure](TP3/CoreStructure.lean), [CorePairs](TP3/CorePairs.lean), [CoreGeneralDegree](TP3/CoreGeneralDegree.lean) |
| Finite weights and the interaction of inserted pairs | [Weight](TP3/Sharp/Weight.lean), [PairInteractions](TP3/Sharp/PairInteractions.lean), [MidpointUpper](TP3/Sharp/MidpointUpper.lean) |
| Direct midpoint inequality, including the influence of other pairs | [Influence](TP3/Sharp/Influence.lean), [MidpointGain](TP3/Sharp/MidpointGain.lean), [VertexStep](TP3/Sharp/VertexStep.lean) |
| Iteration over vertices and pairs of high codegree | [Assignment](TP3/Sharp/Assignment.lean), [PairSteps](TP3/Sharp/PairSteps.lean), [ParameterBound](TP3/Sharp/ParameterBound.lean) |
| Maximum-degree estimate and passage to average degree | [Scales](TP3/Sharp/Scales.lean), [AverageDegree](TP3/Sharp/AverageDegree.lean), [Independence](TP3/Sharp/Independence.lean) |
| Lower bound using weighted counts of linear triple systems | [LowerWeights](TP3/Sharp/LowerWeights.lean), [LowerExistence](TP3/Sharp/LowerExistence.lean), [LowerScale](TP3/Sharp/LowerScale.lean) |
| Final Ramsey bounds | [Ramsey](TP3/Sharp/Ramsey.lean) |

The midpoint proof uses finite product weights and successively allows pairs
of small conflict degree. It controls the changes in the remaining factors
using deletion estimates and Cauchy–Schwarz. The constants in the numerical
estimates are chosen for convenience, and the Ramsey reduction uses the
proved maximum-degree bound $3n$. The lower bound counts linear triple
systems with a positive weight per selected edge, equivalent to the
red/blue shades counting argument in the paper. Its recolouring estimates
and parameter choice are fully formalized.

### Context

The question of the order for the three-edge path was asked by
[Cooper and Mubayi](https://arxiv.org/abs/1312.0813), later reiterated by
[Bohman, Mubayi and Picollelli](https://arxiv.org/abs/1407.7192).
[Mattheus, Mubayi, Nie and Verstraëte](https://arxiv.org/abs/2409.01442)
suggested the full asymptotic order and independence-number approach.
The sharp formalization proves both directions from the definitions.
The tight-tree consequence in the paper's abstract is outside the scope of
the compared formalization.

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
In fact, we prove a stronger statement that yields the upper bound.
For all sufficiently large $d$, every triple system on $n$ vertices
with average degree at most $d$ and containing no $P_3$ has an independent
set of size at least $c n\sqrt{(\log d)/d}$, where $c>0$ is an absolute constant.
For a fixed 3-uniform tight tree $T$ with at least two edges,
we prove that its Ramsey number $r(T,t)$ versus a clique of size
$t$ has order $t^2/\log t$ if all edges of $T$ share a vertex.
In the remaining case, Nie [\[32\]](https://doi.org/10.1002/jgt.70054) proved that $r(T,t)$ has order $t^2$.

## Building

The project uses Lean `v4.35.0`, pinned in
[`lean-toolchain`](lean-toolchain), and Mathlib at commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
All Git dependencies and their exact revisions are specified in
[`lake-manifest.json`](lake-manifest.json). With
[Elan](https://github.com/leanprover/elan) and Git installed, the
verified source snapshot can be checked out and built with

```bash
git clone https://github.com/methuku-git-hub/tp3-ramsey-lean.git
cd tp3-ramsey-lean
git checkout 2538c74948791a887540080f27ab3dde9a6316ae
lake exe cache get
lake build
lake build +Challenge:olean +Solution:olean +AxiomAudit:olean
lake comparator --config comparator-sharp.json
```

The cache command optionally downloads available Mathlib build artifacts.
The default target builds the Solution, and the explicit build command
checks both Challenge and Solution and runs the axiom audit.
Comparator checks the challenge and proof in separate environments.
The macOS local run uses `--inadvisably-no-sandbox` because Bubblewrap
is unavailable there. Palomar's Linux workflow supplies the sandbox and
protected checker configuration.

## Verification

The exact snapshot `2538c74948791a887540080f27ab3dde9a6316ae` passed Palomar's
[official mechanical verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51724385967)
and the
[hosted preflight](https://github.com/methuku-git-hub/tp3-ramsey-lean/actions/runs/51723344601).
The [archived official mechanical report](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-25-000122-v1/621a11a5d08e1765577f886ad88e6bbfca0a86bc5c6be01894c860a0abdf5763/mechanical-report.json)
records no warnings or errors.
Lean's kernel accepted the four theorem statements and five named
definitions, the independent con-ron checker accepted 17,421 declarations
in verified mode, and NanoDa passed.

The local checks are recorded in
[`verification/sharp/`](verification/sharp/).
The local axiom audit checked 408 exported `TP3` declarations and
reported only `propext`, `Classical.choice`, and `Quot.sound`.
A fresh Lean kernel replay of the complete Solution environment also passed.

Palomar registered this snapshot on 25 December 2026 as
[PALOMAR-2026-12-25-000122 (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000122&version=1).
The automated editorial review completed with no warnings or requested changes.
The official report and the local checks concern the selected theorem
statements and exact source commit.

## Sources and attribution

The mathematical source is the 24 December 2026 manuscript by
Abhishek Dhawan and Abhishek Methuku, Theorems 1.1 and 1.2, labelled
`thm:ramsey` and `thm:main`. Its LaTeX source SHA-256 is
`1f7123ddba8cdbc25355e34e9bf145acabbf1335d3d3238dec64be0b14e3f60a`.
The abstract above follows the subsequent expository revision of the manuscript,
SHA-256
`9dfb9f993b493a524494c14feae09e56d33ed501ae2c9b10681b287b073f7509`. The formalization and Palomar submission refer to the
exact source snapshot given above.

The earlier Lean formalization in this repository proved
$O(t^2/\log\log t)$. The current proof reuses some of its structural
lemmas and finite-probability infrastructure while proving the new bound.
The initial generic finite-law infrastructure adapted from the
[locally Ramsey project](https://github.com/methuku-git-hub/locally-ramsey-lean)
is now in [`TP3/CoreFiniteProbability.lean`](TP3/CoreFiniteProbability.lean).
The reused source had SHA-256
`77b70967a9c2bec0bb1ff4953b1e7287433078aa0d71ff151fb60bb9538c2403`.
The classical mathematical lower bound goes back to
[Phelps and Rödl (1986)](https://combinatorialpress.com/ars/vol21/).
The existence proof used here is fully formalized.

Abhishek Methuku is the formalization author and responsible maintainer.
OpenAI Codex developed and checked the Lean proofs under his direction,
as disclosed in [`formalization.yaml`](formalization.yaml).
The paper's authorship is Abhishek Dhawan and Abhishek Methuku.

## License and further reading

The repository is licensed under [Apache 2.0](LICENSE). The
[project metadata](formalization.yaml),
[Comparator configuration](comparator-sharp.json),
[Challenge statements](Challenge.lean) and
[proof source](TP3/Sharp/Ramsey.lean) provide further details.
