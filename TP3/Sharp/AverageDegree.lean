module

public import TP3.Sharp.Scales
public import TP3.CoreVertexRestriction
public import TP3.CoreGeneralDegree

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At least half of the vertices have degree at most twice the average. -/
theorem low_degree_half (H : Finset (Finset V)) (hH : IsTripleSystem H) {d : ℝ}
    (hd : 0 < d) (havg : 3*(H.card:ℝ) ≤ (Fintype.card V:ℝ)*d) :
    (Fintype.card V:ℝ) ≤
      2*((Finset.univ.filter (fun v : V => (degree H v:ℝ) ≤ 2*d)).card:ℝ) := by
  let A := Finset.univ.filter (fun v : V => (degree H v:ℝ) ≤ 2*d)
  let B := Finset.univ.filter (fun v : V => ¬ (degree H v:ℝ) ≤ 2*d)
  have hsum : ∑ v : V, (degree H v:ℝ) = 3*(H.card:ℝ) := by
    exact_mod_cast sum_degree_triples hH
  have hbad : (B.card:ℝ)*(2*d) ≤ (Fintype.card V:ℝ)*d := by
    calc
      _ = ∑ _v ∈ B, 2*d := by simp
      _ ≤ ∑ v ∈ B, (degree H v:ℝ) := Finset.sum_le_sum (fun v hv =>
        (lt_of_not_ge (Finset.mem_filter.mp hv).2).le)
      _ ≤ ∑ v : V, (degree H v:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ _ := by rw [hsum]; exact havg
  have hb : 2*(B.card:ℝ) ≤ Fintype.card V := by
    apply le_of_mul_le_mul_right _ hd
    nlinarith only [hbad]
  have hcard : (A.card:ℝ)+(B.card:ℝ)=Fintype.card V := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset V))
      (p:=fun v => (degree H v:ℝ) ≤ 2*d)).trans (Finset.card_univ : _ = Fintype.card V)
  change (Fintype.card V:ℝ) ≤ 2*(A.card:ℝ)
  linarith only [hb,hcard]

theorem sqrt_average_loss {d : ℝ} (hd : 1 ≤ d) :
    (1/2:ℝ)*Real.sqrt (Real.log d/d) ≤ Real.sqrt (Real.log (2*d)/(2*d)) := by
  have hdpos : 0 < d := by linarith
  have hlog : Real.log d ≤ Real.log (2*d) := Real.log_le_log hdpos (by linarith)
  have hl0 : 0 ≤ Real.log d := Real.log_nonneg hd
  have h0 : 0 ≤ Real.log d/d := div_nonneg hl0 hdpos.le
  have h1 : 0 ≤ Real.log (2*d)/(2*d) := div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  apply (Real.le_sqrt (by positivity) h1).mpr
  rw [mul_pow,Real.sq_sqrt h0]
  have hratio := div_le_div_of_nonneg_right hlog hdpos.le
  have heq : Real.log (2*d)/d = 2*(Real.log (2*d)/(2*d)) := by
    field_simp
  rw [heq] at hratio
  norm_num
  linarith

/-- The full average-degree estimate of Theorem 1.2, for an arbitrary
finite ambient vertex type. -/
theorem independence_average (H : Finset (Finset V)) (hH : IsTripleSystem H)
    (hfree : ¬ HasTightPath H) {d : ℝ} (hd : Real.exp 2000 ≤ d)
    (havg : 3*(H.card:ℝ) ≤ (Fintype.card V:ℝ)*d) :
    ∃ S : Finset V, Independent H S ∧
      (1/16000:ℝ)*(Fintype.card V:ℝ)*Real.sqrt (Real.log d/d) ≤ S.card := by
  have hd1 : 1 ≤ d := (Real.one_le_exp (by norm_num : (0:ℝ)≤2000)).trans hd
  have hdpos : 0 < d := by linarith
  let T := Finset.univ.filter (fun v : V => (degree H v:ℝ) ≤ 2*d)
  have hT : (Fintype.card V:ℝ) ≤ 2*(T.card:ℝ) :=
    low_degree_half H hH hdpos havg
  have hdeg (v : T) : (degree (vertexRestriction H T) v:ℝ) ≤ 2*d := by
    have h1 : (degree (vertexRestriction H T) v:ℝ) ≤ degree (induced H T) v.val := by
      exact_mod_cast vertexRestriction_degree H T v
    have h2 : (degree (induced H T) v.val:ℝ) ≤ degree H v.val := by
      exact_mod_cast degree_mono (Finset.filter_subset _ _) v.val
    exact h1.trans (h2.trans (Finset.mem_filter.mp v.property).2)
  obtain ⟨I,hI,hsize⟩ := independence_max_degree
    (vertexRestriction H T) (vertexRestriction_triples hH T)
    (vertexRestriction_pathFree hfree T) (d:=2*d)
    (hd.trans (by linarith)) hdeg
  have hsize' : (1/4000:ℝ)*(T.card:ℝ)*Real.sqrt (Real.log (2*d)/(2*d)) ≤ I.card := by
    simpa only [Fintype.card_coe] using hsize
  refine ⟨I.image Subtype.val,vertexRestriction_independent hI,?_⟩
  rw [Finset.card_image_of_injective _ Subtype.val_injective]
  have hcompare := sqrt_average_loss hd1
  have hn : 0 ≤ (Fintype.card V:ℝ) := Nat.cast_nonneg _
  calc
    _ = (1/4000:ℝ)*((Fintype.card V:ℝ)/2)*((1/2:ℝ)*Real.sqrt (Real.log d/d)) := by ring
    _ ≤ (1/4000:ℝ)*(T.card:ℝ)*Real.sqrt (Real.log (2*d)/(2*d)) := by
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (by linarith only [hT]) hcompare (by positivity) (Nat.cast_nonneg _)
    _ ≤ _ := hsize'


end
end TP3.Sharp

