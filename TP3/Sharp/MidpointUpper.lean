module

public import TP3.Sharp.Weight
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sets containing x and avoiding all members of F. -/
def admissible (x : V) (F : Finset (Finset V)) : Finset (Finset V) :=
  Finset.univ.filter (fun T => x ∈ T ∧ Independent F T)

@[simp] theorem mem_admissible {x : V} {F : Finset (Finset V)} {T : Finset V} :
    T ∈ admissible x F ↔ x ∈ T ∧ Independent F T := by
  simp [admissible]

omit [Fintype V] in
theorem independent_insert {F : Finset (Finset V)} {e T : Finset V} :
    Independent (insert e F) T ↔ Independent F T ∧ ¬ e ⊆ T := by
  constructor
  · intro h
    exact ⟨fun f hf => h f (Finset.mem_insert_of_mem hf), h e (Finset.mem_insert_self _ _)⟩
  · rintro ⟨h,he⟩ f hf
    rcases Finset.mem_insert.mp hf with hfe|hf
    · exact hfe ▸ he
    · exact h f hf

theorem admissible_insert (x : V) (F : Finset (Finset V)) (e : Finset V) :
    admissible x (insert e F) = (admissible x F).filter (fun T => ¬ e ⊆ T) := by
  ext T
  simp only [mem_admissible, Finset.mem_filter, independent_insert]
  tauto

variable {G : Finset (Finset V)} (a : Factors G)

def bonus (F : Finset (Finset V)) (T : Finset V) : ℝ :=
  ∏ e ∈ F, (1 + a.insertRatio T e / 4)

def penalty (P : Finset (Finset V)) (T : Finset V) : ℝ :=
  ∏ e ∈ P, if e ⊆ T then (1 / 4 : ℝ) else 1

omit [Fintype V] in
theorem bonus_nonneg (F : Finset (Finset V)) (T : Finset V) :
    0 ≤ bonus a F T := by
  apply Finset.prod_nonneg
  intro e _
  linarith [a.insertRatio_nonneg T e]

omit [Fintype V] in
theorem bonus_anti (F : Finset (Finset V)) {S T : Finset V} (h : S ⊆ T) :
    bonus a F T ≤ bonus a F S := by
  apply Finset.prod_le_prod₀
  · intro e _
    linarith [a.insertRatio_nonneg T e]
  · intro e _
    linarith [a.ratio_anti (e:=e) h]

omit [Fintype V] in
theorem penalty_nonneg (P : Finset (Finset V)) (T : Finset V) :
    0 ≤ penalty P T := by
  apply Finset.prod_nonneg
  intro e _
  split <;> norm_num

omit [Fintype V] in
theorem penalty_anti (P : Finset (Finset V)) {S T : Finset V} (h : S ⊆ T) :
    penalty P T ≤ penalty P S := by
  apply Finset.prod_le_prod₀
  · intro e _
    split <;> norm_num
  · intro e _
    by_cases he : e ⊆ S
    · simp [he,he.trans h]
    · simp [he]
      split <;> norm_num

def mixedSum (x : V) (F P : Finset (Finset V)) : ℝ :=
  ∑ T ∈ admissible x F, a.weight T * bonus a F T * penalty P T

/-- Move one soft restriction to the family of forbidden pairs. Deleting
the pair from a set that contains it can only increase the other
insertion bonuses and the remaining penalties. -/
theorem move_pair (x : V) (F P : Finset (Finset V)) (e : Finset V)
    (heF : e ∉ F) (heP : e ∉ P) (hex : x ∉ e) (hne : e.Nonempty) :
    mixedSum a x F (insert e P) ≤ mixedSum a x (insert e F) P := by
  let keep := admissible x (insert e F)
  let lost := (admissible x F).filter (fun T => e ⊆ T)
  let base := fun T => a.weight T * bonus a F T * penalty P T
  have hbase (T : Finset V) : 0 ≤ base T :=
    mul_nonneg (mul_nonneg (a.weight_nonneg _) (bonus_nonneg a _ _))
      (penalty_nonneg _ _)
  have hsplit : mixedSum a x F (insert e P) =
      (∑ T ∈ keep, base T) + ∑ U ∈ lost, base U / 4 := by
    unfold mixedSum
    simp only [penalty, Finset.prod_insert heP]
    have hpoint : ∀ T : Finset V,
        a.weight T * bonus a F T * ((if e ⊆ T then (1 / 4 : ℝ) else 1) *
          ∏ f ∈ P, if f ⊆ T then (1/4 : ℝ) else 1) =
        (if e ⊆ T then base T / 4 else base T) := by
      intro T
      by_cases h : e ⊆ T
      · simp [h,base,penalty]
        ring
      · simp [h,base,penalty]
    simp_rw [hpoint]
    have hh := Finset.sum_filter_add_sum_filter_not (admissible x F)
      (fun T => e ⊆ T) (fun T => if e ⊆ T then base T / 4 else base T)
    have h1 : (∑ T ∈ lost, (if e ⊆ T then base T / 4 else base T)) =
        ∑ T ∈ lost, base T / 4 := by
      apply Finset.sum_congr rfl
      intro T hT
      simp [(Finset.mem_filter.mp hT).2]
    have h2 : (∑ T ∈ keep, (if e ⊆ T then base T / 4 else base T)) =
        ∑ T ∈ keep, base T := by
      apply Finset.sum_congr rfl
      intro T hT
      have hh' := (independent_insert.mp (mem_admissible.mp hT).2).2
      simp [hh']
    rw [← admissible_insert x F e] at hh
    change (∑ T ∈ lost, if e ⊆ T then base T / 4 else base T) +
      (∑ T ∈ keep, if e ⊆ T then base T / 4 else base T) = _ at hh
    rw [h1,h2] at hh
    linarith
  have hnew : mixedSum a x (insert e F) P =
      (∑ T ∈ keep, base T) + ∑ T ∈ keep, base T * (a.insertRatio T e / 4) := by
    unfold mixedSum
    simp only [bonus, Finset.prod_insert heF]
    change (∑ T ∈ keep, _) = _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    unfold base bonus penalty
    ring
  rw [hsplit,hnew]
  apply add_le_add_right
  apply Finset.sum_le_sum_of_injOn (fun U => U \ e)
  · intro U hU W hW heq
    change U \ e = W \ e at heq
    have hu : e ⊆ U := (Finset.mem_filter.mp hU).2
    have hw : e ⊆ W := (Finset.mem_filter.mp hW).2
    calc U = (U \ e) ∪ e := (Finset.sdiff_union_of_subset hu).symm
      _ = (W \ e) ∪ e := by rw [heq]
      _ = W := Finset.sdiff_union_of_subset hw
  · intro T hT
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hT
    have hu := mem_admissible.mp (Finset.mem_filter.mp hU).1
    apply mem_admissible.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hu.1,hex⟩,independent_insert.mpr ⟨?_,?_⟩⟩
    · exact independent_mono hu.2 Finset.sdiff_subset
    · intro he
      obtain ⟨v,hv⟩ := hne
      exact (Finset.mem_sdiff.mp (he hv)).2 hv
  · intro U hU
    have heU : e ⊆ U := (Finset.mem_filter.mp hU).2
    have hdis : Disjoint (U \ e) e :=
      Finset.disjoint_left.mpr (fun _ hv => (Finset.mem_sdiff.mp hv).2)
    have hW : a.weight U = a.weight (U \ e) * a.insertRatio (U \ e) e := by
      rw [← a.weight_union hdis, Finset.sdiff_union_of_subset heU]
    have hB := bonus_anti a F (S:=U \ e) (T:=U) Finset.sdiff_subset
    have hP := penalty_anti P (S:=U \ e) (T:=U) Finset.sdiff_subset
    have hh : bonus a F U * penalty P U ≤ bonus a F (U \ e) * penalty P (U \ e) :=
      mul_le_mul hB hP (penalty_nonneg _ _) (bonus_nonneg a _ _)
    unfold base
    rw [hW]
    calc
      _ = a.weight (U \ e) * (a.insertRatio (U \ e) e / 4) *
          (bonus a F U * penalty P U) := by ring
      _ ≤ a.weight (U \ e) * (a.insertRatio (U \ e) e / 4) *
          (bonus a F (U \ e) * penalty P (U \ e)) :=
        mul_le_mul_of_nonneg_left hh
          (mul_nonneg (a.weight_nonneg _) (by linarith [a.insertRatio_nonneg (U \ e) e]))
      _ = _ := by ring
  · intro T _ _
    exact mul_nonneg (hbase T) (by linarith [a.insertRatio_nonneg T e])

/-- By induction, all soft restrictions can be moved into the bonuses. -/
theorem move_all (x : V) (F P : Finset (Finset V))
    (hdis : Disjoint F P) (hP : ∀ e ∈ P, x ∉ e ∧ e.Nonempty) :
    mixedSum a x F P ≤ mixedSum a x (F ∪ P) ∅ := by
  induction P using Finset.induction_on generalizing F with
  | empty => simp
  | @insert e P he ih =>
    have heF : e ∉ F := fun hf =>
      (Finset.disjoint_left.mp hdis hf) (Finset.mem_insert_self _ _)
    have hd : Disjoint (insert e F) P := by
      apply Finset.disjoint_left.mpr
      intro f hf hp
      rcases Finset.mem_insert.mp hf with rfl|hf
      · exact he hp
      · exact Finset.disjoint_left.mp hdis hf (Finset.mem_insert_of_mem hp)
    have he' := hP e (Finset.mem_insert_self _ _)
    calc
      _ ≤ mixedSum a x (insert e F) P := move_pair a x F P e heF he he'.1 he'.2
      _ ≤ mixedSum a x (insert e F ∪ P) ∅ :=
        ih _ hd (fun f hf => hP f (Finset.mem_insert_of_mem hf))
      _ = _ := by rw [Finset.insert_union, Finset.union_insert]

/-- The two comparison sums and the auxiliary sum obtained by Cauchy--Schwarz. -/
def softSum (x : V) (M : Finset (Finset V)) : ℝ :=
  ∑ T ∈ admissible x ∅, a.weight T * penalty M T

def avoidSum (x : V) (M : Finset (Finset V)) : ℝ :=
  ∑ T ∈ admissible x M, a.weight T

def augmented (F : Finset (Finset V)) (T : Finset V) : ℝ :=
  a.weight T * (bonus a F T) ^ 2

def potential (x : V) (F : Finset (Finset V)) : ℝ :=
  ∑ T ∈ admissible x F, augmented a F T

omit [Fintype V] in
theorem augmented_nonneg (F : Finset (Finset V)) (T : Finset V) :
    0 ≤ augmented a F T :=
  mul_nonneg (a.weight_nonneg _) (sq_nonneg _)

theorem potential_empty (x : V) : potential a x ∅ = avoidSum a x ∅ := by
  simp [potential,avoidSum,augmented,bonus]

theorem softSum_nonneg (x : V) (M : Finset (Finset V)) : 0 ≤ softSum a x M :=
  Finset.sum_nonneg (fun T _ => mul_nonneg (a.weight_nonneg T) (penalty_nonneg _ _))

theorem avoidSum_nonneg (x : V) (M : Finset (Finset V)) : 0 ≤ avoidSum a x M :=
  Finset.sum_nonneg (fun T _ => a.weight_nonneg T)

/-- The first part of the midpoint comparison. -/
theorem soft_sq_le (x : V) (M : Finset (Finset V))
    (hM : ∀ e ∈ M, x ∉ e ∧ e.Nonempty) :
    softSum a x M ^ 2 ≤ avoidSum a x M * potential a x M := by
  have hh := move_all a x ∅ M (by simp) hM
  have hh' : softSum a x M ≤ ∑ T ∈ admissible x M, a.weight T * bonus a M T := by
    simpa only [mixedSum,softSum,bonus,Finset.prod_empty,mul_one,one_mul,
      Finset.empty_union,penalty] using hh
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (admissible x M)
    (fun T => Real.sqrt (a.weight T)) (fun T => Real.sqrt (a.weight T) * bonus a M T)
  have h1 (T : Finset V) :
      Real.sqrt (a.weight T) * (Real.sqrt (a.weight T) * bonus a M T) =
        a.weight T * bonus a M T := by
    rw [← mul_assoc, Real.mul_self_sqrt (a.weight_nonneg T)]
  have h2 (T : Finset V) :
      (Real.sqrt (a.weight T) * bonus a M T)^2 = augmented a M T := by
    rw [mul_pow,Real.sq_sqrt (a.weight_nonneg T)]
    rfl
  simp only [h1,h2,Real.sq_sqrt (a.weight_nonneg _)] at hcs
  calc
    _ ≤ (∑ T ∈ admissible x M, a.weight T * bonus a M T)^2 :=
      pow_le_pow_left₀ (softSum_nonneg a x M) hh' 2
    _ ≤ _ := hcs

end
end TP3.Sharp

