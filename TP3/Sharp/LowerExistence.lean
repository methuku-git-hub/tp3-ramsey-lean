module

public import TP3.Sharp.LowerWeights
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem neighbours_triple_card {A : Finset (Finset V)} (hA : IsTripleSystem A)
    {e : Finset V} (he : e.card=3) :
    (neighboursOfTriple A e).card ≤ 3*Fintype.card V := by
  let E := e.powersetCard 2
  let N := fun p : Finset V => A.filter (fun f => p ⊆ f)
  have hsub : neighboursOfTriple A e ⊆ E.biUnion N := by
    intro f hf
    obtain ⟨hfA,hc⟩ := Finset.mem_filter.mp hf
    obtain ⟨p,hp,hpc⟩ := Finset.exists_subset_card_eq hc
    have hpe : p ⊆ e := hp.trans Finset.inter_subset_left
    have hpf : p ⊆ f := hp.trans Finset.inter_subset_right
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_powersetCard.mpr ⟨hpe,hpc⟩,
      Finset.mem_filter.mpr ⟨hfA,hpf⟩⟩
  have hN (p : Finset V) (hp : p ∈ E) : (N p).card ≤ Fintype.card V := by
    obtain ⟨_,hp2⟩ := Finset.mem_powersetCard.mp hp
    change ((A.filter (fun f => p⊆f)).card) ≤ _
    rw [← completions_card hA p hp2]
    exact Finset.card_le_univ _
  calc
    _ ≤ (E.biUnion N).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ E, (N p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ E, Fintype.card V := Finset.sum_le_sum hN
    _ = _ := by simp [E,Finset.card_powersetCard,he]

omit [Fintype V] in
theorem linear_pathFree {H : Finset (Finset V)} (h : Linear H) :
    ¬ HasTightPath H := by
  rintro ⟨a,b,c,d,e,hd,habc,hbcd,_⟩
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,forall_eq_or_imp] at hd
  have hab : a ≠ b := by tauto
  have hac : a ≠ c := by tauto
  have had : a ≠ d := by tauto
  have hbc : b ≠ c := by tauto
  have hn : ({a,b,c} : Finset V) ≠ {b,c,d} := by
    intro hh
    have ha : a ∈ ({b,c,d}:Finset V) := hh ▸ (by simp : a∈({a,b,c}:Finset V))
    simp [hab,hac,had] at ha
  have hsub : ({b,c} : Finset V) ⊆ ({a,b,c} : Finset V) ∩ {b,c,d} := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_inter] at hx ⊢
    tauto
  have h1 := Finset.card_le_card hsub
  have h2 := h _ habc _ hbcd hn
  rw [show ({b,c} : Finset V).card = 2 by simp [hbc]] at h1
  omega

/-- If the mass lost by the union bound is strictly smaller than the
total mass, there is a linear triple system with no independent t-set. -/
theorem linear_exists (t : ℕ) {lam : ℝ} (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hc : (3*(Fintype.card V : ℝ))*lam ≤ 1/2)
    (hcount : ((Fintype.card V : ℝ)^t)*(1-lam/2)^(t.choose 3) < 1) :
    ∃ H : Finset (Finset V), IsTripleSystem H ∧ Linear H ∧
      ∀ S : Finset V, S.card=t → ¬ Independent H S := by
  let A := (Finset.univ : Finset V).powersetCard 3
  let U := (Finset.univ : Finset V).powersetCard t
  let Z := redSum lam A
  let W := redWeight lam (V:=V)
  have hZ : 0 < Z := redSum_pos hl A
  have hA : IsTripleSystem A := fun f hf => (Finset.mem_powersetCard.mp hf).2
  have hstep (S : Finset V) (hs : S ∈ U) :
      redSum lam (A \ S.powersetCard 3) ≤ (1-lam/2)^(t.choose 3)*Z := by
    have hsub : S.powersetCard 3 ⊆ A := by
      intro f hf
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp hf).2⟩
    have hs' : S.card=t := (Finset.mem_powersetCard.mp hs).2
    have hbd (f : Finset V) (hf : f ∈ A) :
        ((neighboursOfTriple A f).card : ℝ)*lam ≤ 1/2 := by
      have h1 : ((neighboursOfTriple A f).card : ℝ) ≤ 3*(Fintype.card V : ℝ) := by
        exact_mod_cast neighbours_triple_card hA (hA f hf)
      exact (mul_le_mul_of_nonneg_right h1 hl).trans hc
    have h := redSum_remove_contract hl hl1 hsub (fun f hf => by rw [hA f hf]; decide) hbd
    simpa only [Finset.card_powersetCard,hs'] using h
  by_contra! hn
  have hbad (L : Finset (Finset V)) (hL : L ∈ legal A) :
      ∃ S ∈ U, L ∈ legal (A \ S.powersetCard 3) := by
    obtain ⟨hsub,hlin⟩ := mem_legal.mp hL
    have htri : IsTripleSystem L := fun f hf => hA f (hsub hf)
    obtain ⟨S,hs,hi⟩ := hn L htri hlin
    refine ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩,mem_legal.mpr ⟨?_,hlin⟩⟩
    intro f hf
    exact Finset.mem_sdiff.mpr ⟨hsub hf,fun h => hi f hf (Finset.mem_powersetCard.mp h).1⟩
  have hsum : Z ≤ ∑ S ∈ U, redSum lam (A \ S.powersetCard 3) := by
    calc
      Z ≤ ∑ L ∈ legal A, ∑ S ∈ U, if L ∈ legal (A \ S.powersetCard 3) then W L else 0 := by
        apply Finset.sum_le_sum
        intro L hL
        obtain ⟨S,hs,hmem⟩ := hbad L hL
        have h := Finset.single_le_sum (s:=U)
          (f:=fun S => if L ∈ legal (A \ S.powersetCard 3) then W L else 0)
          (fun T _ => by split
                         · exact redWeight_nonneg hl L
                         · exact le_rfl) hs
        simpa [hmem,W] using h
      _ = ∑ S ∈ U, redSum lam (A \ S.powersetCard 3) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S _
        rw [← Finset.sum_filter]
        have heq : (legal A).filter (fun L => L ∈ legal (A \ S.powersetCard 3)) =
            legal (A \ S.powersetCard 3) := by
          ext L
          simp only [Finset.mem_filter]
          exact ⟨And.right,fun h => ⟨legal_subset Finset.sdiff_subset h,h⟩⟩
        rw [heq]
        rfl
  have hU : (U.card : ℝ) ≤ (Fintype.card V : ℝ)^t := by
    have h := Nat.choose_le_pow (Fintype.card V) t
    simpa [U,Finset.card_powersetCard] using (by exact_mod_cast h :
      ((Fintype.card V).choose t : ℝ) ≤ (Fintype.card V : ℝ)^t)
  have hnonneg : 0 ≤ (1-lam/2)^(t.choose 3) * Z := by
    apply mul_nonneg _ hZ.le
    exact pow_nonneg (by linarith) _
  have hbound : ∑ S ∈ U, redSum lam (A \ S.powersetCard 3) ≤
      ((Fintype.card V : ℝ)^t * (1-lam/2)^t.choose 3)*Z := by
    calc
      _ ≤ ∑ _S ∈ U, (1-lam/2)^t.choose 3 * Z :=
        Finset.sum_le_sum hstep
      _ = (U.card : ℝ)*((1-lam/2)^t.choose 3 * Z) := by simp
      _ ≤ (Fintype.card V : ℝ)^t * ((1-lam/2)^t.choose 3 * Z) :=
        mul_le_mul_of_nonneg_right hU hnonneg
      _ = _ := by ring
  have hlt := mul_lt_mul_of_pos_right hcount hZ
  linarith only [hsum,hbound,hlt]

end
end TP3.Sharp

