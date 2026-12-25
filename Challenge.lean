module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Pairwise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The sharp Ramsey number of the three-edge tight path

Theorems 1.1 and 1.2 of the manuscript by Abhishek Dhawan and Abhishek
Methuku. The red triples are represented by H, and a blue clique is
an independent set. The path consists of three consecutive triples
on five distinct vertices. Additional red edges are allowed.

All logarithms are natural. The average-degree hypothesis is written
as an inequality on the sum of degrees, covering the empty vertex set.
The constants and thresholds are absolute. The last theorem compares
the actual least integer with the Ramsey property; the two witness
theorems also certify its existence and the lower-bound examples.
The deliberate placeholders specify the independent Comparator targets.
-/

namespace TP3

section
variable {V : Type*} [DecidableEq V]

/-- A triple system is a family of three-element subsets of its vertex set. -/
def IsTripleSystem (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, e.card = 3

/-- The three-edge tight path consists of abc, bcd, and cde
on five distinct vertices. Additional edges are permitted. -/
def HasTightPath (H : Finset (Finset V)) : Prop :=
  ∃ a b c d e : V, [a, b, c, d, e].Pairwise (· ≠ ·) ∧
    {a, b, c} ∈ H ∧ {b, c, d} ∈ H ∧ {c, d, e} ∈ H

/-- A set is independent when it contains no edge of the triple system. -/
def Independent (H : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ e ∈ H, ¬ e ⊆ S

end

noncomputable section

/-- The finite red-blue Ramsey property. H is the red family. -/
def RamseyAt (n t : ℕ) : Prop :=
  ∀ H : Finset (Finset (Fin n)), IsTripleSystem H →
    HasTightPath H ∨ ∃ S : Finset (Fin n), S.card = t ∧ Independent H S

/-- The least n with the tight-path-versus-clique Ramsey property. -/
def tightRamsey (t : ℕ) : ℕ := sInf {n : ℕ | RamseyAt n t}

theorem independence_bound_sharp :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℝ, 1 < d₀ ∧
      ∀ (n : ℕ) (d : ℝ), d₀ ≤ d →
        ∀ H : Finset (Finset (Fin n)), IsTripleSystem H → ¬ HasTightPath H →
          3*(H.card:ℝ) ≤ (n:ℝ)*d →
          ∃ S : Finset (Fin n), Independent H S ∧
            c*(n:ℝ)*Real.sqrt (Real.log d/d) ≤ S.card := by
  sorry

theorem ramsey_upper_bound_sharp :
    ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℕ, 3 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t →
        ∃ N : ℕ, (N : ℝ) ≤ C * (t : ℝ) ^ 2 / Real.log (t : ℝ) ∧ RamseyAt N t := by
  sorry

theorem ramsey_lower_bound_sharp :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, 3 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t →
        ∃ N : ℕ, c*(t:ℝ)^2/Real.log (t:ℝ) ≤ N ∧ ¬ RamseyAt N t := by
  sorry

theorem ramsey_sharp_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ t₀ : ℕ, 3 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t →
        c*(t:ℝ)^2/Real.log (t:ℝ) ≤ (tightRamsey t:ℝ) ∧
        (tightRamsey t:ℝ) ≤ C*(t:ℝ)^2/Real.log (t:ℝ) := by
  sorry

end
end TP3
