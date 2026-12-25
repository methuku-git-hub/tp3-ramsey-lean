module

public import TP3.CoreStructure
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators

noncomputable section
variable {V : Type*} [DecidableEq V]

/-- A product of factors associated with vertices and edges. Edge factors
are between zero and one, so adding a vertex cannot enable a previously
forbidden configuration. -/
structure Factors (G : Finset (Finset V)) where
  vertex : V → ℝ
  edge : Finset V → ℝ
  vertex_nonneg : ∀ v, 0 ≤ vertex v
  edge_nonneg : ∀ e, 0 ≤ edge e
  edge_le_one : ∀ e, edge e ≤ 1

namespace Factors

variable {G : Finset (Finset V)} (a : Factors G)

def weight (T : Finset V) : ℝ :=
  (∏ v ∈ T, a.vertex v) * ∏ g ∈ induced G T, a.edge g

theorem weight_nonneg (T : Finset V) : 0 ≤ a.weight T :=
  mul_nonneg (Finset.prod_nonneg fun v _ => a.vertex_nonneg v)
    (Finset.prod_nonneg fun g _ => a.edge_nonneg g)

def insertRatio (T e : Finset V) : ℝ :=
  if Disjoint T e then
    (∏ v ∈ e, a.vertex v) *
      ∏ g ∈ induced G (T ∪ e) \ induced G T, a.edge g
  else 0

theorem insertRatio_nonneg (T e : Finset V) : 0 ≤ a.insertRatio T e := by
  unfold insertRatio
  split
  · exact mul_nonneg (Finset.prod_nonneg fun v _ => a.vertex_nonneg v)
      (Finset.prod_nonneg fun g _ => a.edge_nonneg g)
  · exact le_rfl

theorem induced_mono {S T : Finset V} (h : S ⊆ T) :
    induced G S ⊆ induced G T := by
  intro g hg
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1,
    (Finset.mem_filter.mp hg).2.trans h⟩

theorem weight_union {T e : Finset V} (h : Disjoint T e) :
    a.weight (T ∪ e) = a.weight T * a.insertRatio T e := by
  have hsub : induced G T ⊆ induced G (T ∪ e) :=
    induced_mono Finset.subset_union_left
  unfold weight insertRatio
  rw [ite_eq_left h, Finset.prod_union h, ← Finset.prod_sdiff hsub]
  ring

theorem ratio_le_vertices (T e : Finset V) :
    a.insertRatio T e ≤ ∏ v ∈ e, a.vertex v := by
  unfold insertRatio
  split
  · exact mul_le_of_le_one_right
      (Finset.prod_nonneg fun v _ => a.vertex_nonneg v)
      (Finset.prod_le_one₀ (fun g _ => a.edge_nonneg g)
        (fun g _ => a.edge_le_one g))
  · exact Finset.prod_nonneg fun v _ => a.vertex_nonneg v

theorem ratio_le_pow (T e : Finset V) {q : ℝ} (_hq : 0 ≤ q)
    (h : ∀ v ∈ e, a.vertex v ≤ q) :
    a.insertRatio T e ≤ q ^ e.card := by
  calc
    _ ≤ ∏ v ∈ e, a.vertex v := a.ratio_le_vertices T e
    _ ≤ ∏ _v ∈ e, q :=
      Finset.prod_le_prod₀ (fun v _ => a.vertex_nonneg v) h
    _ = _ := by simp

/-- Inserting a disjoint set into a larger set can only complete more edges. -/
theorem ratio_anti {S T e : Finset V} (hST : S ⊆ T) :
    a.insertRatio T e ≤ a.insertRatio S e := by
  by_cases ht : Disjoint T e
  · have hs := ht.mono_left hST
    rw [insertRatio, ite_eq_left ht, insertRatio, ite_eq_left hs]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun v _ => a.vertex_nonneg v)
    apply Finset.prod_le_prod_of_subset_of_le_one₀
    · intro g hg
      obtain ⟨hg1,hg2⟩ := Finset.mem_sdiff.mp hg
      obtain ⟨hgG,hgsub⟩ := Finset.mem_filter.mp hg1
      have hnew : ¬ g ⊆ S := fun h => hg2 (Finset.mem_filter.mpr ⟨hgG,h⟩)
      have hnot : ¬ g ⊆ T := by
        intro hgt
        apply hnew
        intro v hv
        rcases Finset.mem_union.mp (hgsub hv) with hvS | hve
        · exact hvS
        · exact False.elim (Finset.disjoint_left.mp ht (hgt hv) hve)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hgG,?_⟩,?_⟩
      · exact hgsub.trans (Finset.union_subset_union hST (Finset.Subset.rfl))
      · intro h
        exact hnot (Finset.mem_filter.mp h).2
    · exact fun g _ => a.edge_nonneg g
    · exact fun g _ _ => a.edge_le_one g
  · rw [insertRatio, ite_eq_right ht]
    exact a.insertRatio_nonneg S e

theorem weight_sdiff_bound {T e : Finset V} (heT : e ⊆ T)
    {q : ℝ} (hq : 0 ≤ q) (h : ∀ v ∈ e, a.vertex v ≤ q) :
    a.weight T ≤ a.weight (T \ e) * q ^ e.card := by
  have hd : Disjoint (T \ e) e := by
    exact Finset.disjoint_left.mpr (fun v hv => (Finset.mem_sdiff.mp hv).2)
  calc
    _ = a.weight ((T \ e) ∪ e) := by rw [Finset.sdiff_union_of_subset heT]
    _ = a.weight (T \ e) * a.insertRatio (T \ e) e := a.weight_union hd
    _ ≤ _ := mul_le_mul_of_nonneg_left (a.ratio_le_pow _ _ hq h)
      (a.weight_nonneg _)

theorem weight_erase_bound (T : Finset V) {v : V} (hv : v ∈ T)
    {q : ℝ} (hq : 0 ≤ q) (h : a.vertex v ≤ q) :
    a.weight T ≤ q * a.weight (T.erase v) := by
  have hh := a.weight_sdiff_bound (Finset.singleton_subset_iff.mpr hv) hq
    (fun u hu => by simpa using (show u = v from Finset.mem_singleton.mp hu) ▸ h)
  simpa [Finset.sdiff_singleton_eq_erase, mul_comm] using hh

/-- New edge factors for inserting f are unchanged by the disjoint
insertion of e unless some edge completed by the union meets both pairs. -/
theorem ratio_eq_of_no_cross {T e f : Finset V} (_hte : Disjoint T e)
    (hef : Disjoint e f)
    (hcross : ∀ g ∈ G, g ⊆ T ∪ e ∪ f → Disjoint g e ∨ Disjoint g f) :
    a.insertRatio (T ∪ e) f = a.insertRatio T f := by
  by_cases htf : Disjoint T f
  · rw [insertRatio, ite_eq_left (Finset.disjoint_union_left.mpr ⟨htf,hef⟩),
      insertRatio, ite_eq_left htf]
    congr 1
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext g
    simp only [Finset.mem_sdiff, induced, Finset.mem_filter, not_and]
    constructor
    · rintro ⟨⟨hg,hsub⟩,hn⟩
      have hnot : ¬ g ⊆ T ∪ e := hn hg
      have hgf : ¬ Disjoint g f := by
        intro hd
        apply hnot
        intro v hv
        exact (Finset.mem_union.mp (hsub hv)).resolve_right
          (Finset.disjoint_left.mp hd hv)
      have hge := (hcross g hg hsub).resolve_right hgf
      refine ⟨⟨hg,?_⟩,?_⟩
      · intro v hv
        rcases Finset.mem_union.mp (hsub hv) with hv'|hv'
        · exact Finset.mem_union_left _ ((Finset.mem_union.mp hv').resolve_right
            (Finset.disjoint_left.mp hge hv))
        · exact Finset.mem_union_right _ hv'
      · intro _ hgT
        exact hnot (hgT.trans Finset.subset_union_left)
    · rintro ⟨⟨hg,hsub⟩,hn⟩
      refine ⟨⟨hg,?_⟩,?_⟩
      · intro v hv
        rcases Finset.mem_union.mp (hsub hv) with hv'|hv'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv')
        · exact Finset.mem_union_right _ hv'
      · intro _ hsub'
        apply hn hg
        intro v hv
        rcases Finset.mem_union.mp (hsub hv) with hvT|hvf
        · exact hvT
        · rcases Finset.mem_union.mp (hsub' hv) with hvT|hve
          · exact hvT
          · exact False.elim (Finset.disjoint_left.mp hef hve hvf)
  · have ht' : ¬ Disjoint (T ∪ e) f := fun h =>
      htf (h.mono_left Finset.subset_union_left)
    simp [insertRatio, htf, ht']

end Factors
end
end TP3.Sharp

