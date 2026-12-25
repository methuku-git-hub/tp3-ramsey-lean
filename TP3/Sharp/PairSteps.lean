module

public import TP3.Sharp.VertexStep

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : Finset (Finset V)} (a : Factors G)

def avoiding (F : Finset (Finset V)) : Finset (Finset V) :=
  Finset.univ.filter (Independent F)

omit [DecidableEq V] in
@[simp] theorem mem_avoiding {F : Finset (Finset V)} {T : Finset V} :
    T ∈ avoiding F ↔ Independent F T := by simp [avoiding]

theorem avoiding_insert (F : Finset (Finset V)) (e : Finset V) :
    avoiding (insert e F) = (avoiding F).filter (fun T => ¬ e ⊆ T) := by
  ext T
  simp only [mem_avoiding,Finset.mem_filter,independent_insert]

def restrictSum (F : Finset (Finset V)) : ℝ := ∑ T ∈ avoiding F, a.weight T

theorem restrictSum_nonneg (F : Finset (Finset V)) : 0 ≤ restrictSum a F :=
  Finset.sum_nonneg (fun T _ => a.weight_nonneg T)

theorem restrictSum_empty : restrictSum a ∅ = partition G a := by
  have h : (avoiding (∅ : Finset (Finset V))) = Finset.univ := by
    ext T
    simp [Independent]
  rw [restrictSum,h,partition]

/-- The sets lost when a pair is forbidden inject into the sets retained
by deleting both endpoints. -/
theorem restrict_pair (F : Finset (Finset V)) {e : Finset V} (he : e.card=2)
    {q : ℝ} (hq : 0 ≤ q) (hv : ∀ v ∈ e, a.vertex v ≤ q) :
    restrictSum a F ≤ (1+q^2)*restrictSum a (insert e F) := by
  let A := avoiding (insert e F)
  let B := (avoiding F).filter (fun T => e ⊆ T)
  have hsplit : restrictSum a F = restrictSum a (insert e F) + ∑ T ∈ B, a.weight T := by
    unfold restrictSum
    rw [avoiding_insert]
    exact (Finset.sum_filter_add_sum_filter_not (avoiding F) (fun T => e ⊆ T)
      a.weight).symm.trans (add_comm _ _)
  have hcost : ∑ U ∈ B, a.weight U ≤ q^2 * restrictSum a (insert e F) := by
    unfold restrictSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum_of_injOn (fun T => T \ e)
    · intro U hu W hw heq
      change U \ e = W \ e at heq
      have hu' := (Finset.mem_filter.mp hu).2
      have hw' := (Finset.mem_filter.mp hw).2
      calc U = U \ e ∪ e := (Finset.sdiff_union_of_subset hu').symm
        _ = W \ e ∪ e := by rw [heq]
        _ = W := Finset.sdiff_union_of_subset hw'
    · intro T ht
      obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp ht
      refine mem_avoiding.mpr (independent_insert.mpr ⟨?_,?_⟩)
      · exact independent_mono (mem_avoiding.mp (Finset.mem_filter.mp hu).1)
          Finset.sdiff_subset
      · intro h
        obtain ⟨v,hv'⟩ : e.Nonempty := Finset.card_pos.mp (by rw [he]; decide)
        exact (Finset.mem_sdiff.mp (h hv')).2 hv'
    · intro U hu
      have h := a.weight_sdiff_bound (Finset.mem_filter.mp hu).2 hq hv
      simpa only [he,mul_comm] using h
    · exact fun T _ _ => mul_nonneg (sq_nonneg q) (a.weight_nonneg T)
  rw [hsplit]
  linarith only [hcost]

theorem restrict_all (F : Finset (Finset V)) (hF : IsPairSystem F)
    {q : ℝ} (hq : 0 ≤ q) (hv : ∀ v, a.vertex v ≤ q) :
    partition G a ≤ (1+q^2)^F.card * restrictSum a F := by
  induction F using Finset.induction_on with
  | empty => simp [restrictSum_empty a]
  | @insert e F he ih =>
    have he2 := hF e (Finset.mem_insert_self _ _)
    have hf : IsPairSystem F := fun f hf => hF f (Finset.mem_insert_of_mem hf)
    calc
      _ ≤ (1+q^2)^F.card * restrictSum a F := ih hf
      _ ≤ (1+q^2)^F.card * ((1+q^2)*restrictSum a (insert e F)) :=
        mul_le_mul_of_nonneg_left (restrict_pair a F he2 hq (fun v _ => hv v)) (by positivity)
      _ = _ := by rw [Finset.card_insert_of_notMem he,pow_succ]; ring

end
end TP3.Sharp

