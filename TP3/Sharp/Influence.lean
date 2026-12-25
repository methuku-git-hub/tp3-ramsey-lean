module

public import TP3.Sharp.PairInteractions
public import TP3.Sharp.ProductLoss

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G F : Finset (Finset V)} {e : Finset V}

theorem sum_witness_card (hG : IsTripleSystem G) (he : e.card=2) {d K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ v, (degree F v : ℝ) ≤ K)
    (hd : ∀ v, (degree G v : ℝ) ≤ d) :
    ∑ h : V, ((throughWitness G F e h).card : ℝ) ≤ 6*d*K := by
  calc
    _ ≤ ∑ h : V, ∑ a ∈ e, ((completions G {a,h}).card : ℝ)*K :=
      Finset.sum_le_sum (fun h _ => throughWitness_card G F e h hK)
    _ = ∑ a ∈ e, (∑ h : V, ((completions G {a,h}).card : ℝ))*K := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ _a ∈ e, 3*d*K := by
      apply Finset.sum_le_sum
      intro a _
      have h : ∑ h : V, ((completions G {a,h}).card : ℝ) ≤ 3*(degree G a : ℝ) := by
        exact_mod_cast sum_completion_le_degree hG a
      have h' : 3*(degree G a : ℝ) ≤ 3*d := by linarith [hd a]
      exact mul_le_mul_of_nonneg_right (h.trans h') hK0
    _ = _ := by simp [he]; ring

theorem witness_at_x {x : V} (hex : x ∉ e) (he : e.card=2) {D K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ v, (degree F v : ℝ) ≤ K)
    (hD : ∀ f : Finset V, f.card=2 → ((completions G f).card : ℝ) ≤ D) :
    ((throughWitness G F e x).card : ℝ) ≤ 2*D*K := by
  calc
    _ ≤ ∑ a ∈ e, ((completions G {a,x}).card : ℝ)*K :=
      throughWitness_card G F e x hK
    _ ≤ ∑ _a ∈ e, D*K := by
      apply Finset.sum_le_sum
      intro a ha
      have han : a ≠ x := fun h => hex (h ▸ ha)
      exact mul_le_mul_of_nonneg_right (hD _ (by simp [han])) hK0
    _ = _ := by simp [he]; ring

theorem affected_card_bound (hG : IsTripleSystem G) (he : e.card=2) (T : Finset V)
    {D K : ℝ} (hK : ∀ v, (degree F v : ℝ) ≤ K)
    (hconf : ((conflict G F e).card : ℝ) ≤ 2*D*K) :
    ((affected G F e T).card : ℝ) ≤ 2*K+2*D*K+
      ∑ h ∈ T, ((throughWitness G F e h).card : ℝ) := by
  have h1 : ((incident F e).card : ℝ) ≤ 2*K := by
    simpa [he] using incident_card F e hK
  have h2 : ((T.biUnion (throughWitness G F e)).card : ℝ) ≤
      ∑ h ∈ T, ((throughWitness G F e h).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s:=T) (t:=throughWitness G F e))
  have h3 : ((affected G F e T).card : ℝ) ≤
      ((incident F e).card : ℝ)+((conflict G F e).card : ℝ)+
      ((T.biUnion (throughWitness G F e)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card (affected_subset hG e T)).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  linarith

variable (a : Factors G)

/-- Exchange the order of summing over sets and third-vertex witnesses.
A witness other than x costs an additional factor q. -/
theorem weighted_affected (x : V) (hG : IsTripleSystem G) (he : e.card=2)
    (hex : x ∉ e) {D d K q : ℝ}
    (hK0 : 0 ≤ K) (hq : 0 ≤ q)
    (hK : ∀ v, (degree F v : ℝ) ≤ K)
    (hD : ∀ f : Finset V, f.card=2 → ((completions G f).card : ℝ) ≤ D)
    (hd : ∀ v, (degree G v : ℝ) ≤ d)
    (hvertex : ∀ v ≠ x, a.vertex v ≤ q)
    (hconf : ((conflict G F e).card : ℝ) ≤ 2*D*K) :
    (∑ T ∈ admissible x F, rho a F e T * ((affected G F e T).card : ℝ)) ≤
      K*(2+4*D+6*d*q) * ∑ T ∈ admissible x F, rho a F e T := by
  let A := admissible x F
  let r := rho a F e
  let L := ∑ T ∈ A, r T
  let C := fun h => ((throughWitness G F e h).card : ℝ)
  have hr (T : Finset V) : 0 ≤ r T := rho_nonneg a F e T
  have hL : 0 ≤ L := Finset.sum_nonneg (fun T _ => hr T)
  have hC (h : V) : 0 ≤ C h := Nat.cast_nonneg _
  have hsum : ∑ T ∈ A, r T * (∑ h ∈ T, C h) =
      ∑ h : V, C h * ∑ T ∈ A.filter (fun T => h ∈ T), r T := by
    have hpoint (T : Finset V) : ∑ h ∈ T, C h =
        ∑ h : V, if h ∈ T then C h else 0 := by
      rw [← Finset.sum_filter]
      simp
    simp_rw [hpoint,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T _
    by_cases hh : h ∈ T <;> simp [hh,mul_comm]
  let term := fun h => C h * ∑ T ∈ A.filter (fun T => h ∈ T), r T
  have hx : ((∑ T ∈ A.filter (fun T => x ∈ T), r T)) ≤ L :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun T _ _ => hr T)
  have hTsum : ∑ h : V, C h ≤ 6*d*K := sum_witness_card hG he hK0 hK hd
  have hCx : C x ≤ 2*D*K := witness_at_x hex he hK0 hK hD
  have hrest : ∑ h ∈ Finset.univ.erase x, C h ≤ 6*d*K :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun h _ _ => hC h)).trans hTsum
  have hsum' : ∑ h : V, term h ≤ (2*D*K)*L+(6*d*K)*(q*L) := by
    have hsplit := Finset.sum_erase_add (Finset.univ : Finset V) term (Finset.mem_univ x)
    rw [← hsplit]
    have htx : term x ≤ (2*D*K)*L :=
      (mul_le_mul_of_nonneg_left hx (hC x)).trans (mul_le_mul_of_nonneg_right hCx hL)
    have hrst : ∑ h ∈ Finset.univ.erase x, term h ≤ (6*d*K)*(q*L) := by
      calc
        _ ≤ ∑ h ∈ Finset.univ.erase x, C h*(q*L) := by
          apply Finset.sum_le_sum
          intro h hh
          exact mul_le_mul_of_nonneg_left
            (sum_rho_containing a x F e (Finset.mem_erase.mp hh).1 hq
              (hvertex h (Finset.mem_erase.mp hh).1)) (hC h)
        _ = _ * (q*L) := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hrest (mul_nonneg hq hL)
    linarith
  calc
    _ ≤ ∑ T ∈ A, r T * (2*K+2*D*K + ∑ h ∈ T, C h) :=
      Finset.sum_le_sum (fun T _ =>
        mul_le_mul_of_nonneg_left (affected_card_bound hG he T hK hconf) (hr T))
    _ = (2*K+2*D*K)*L + ∑ T ∈ A, r T * ∑ h ∈ T, C h := by
      simp only [mul_add,Finset.sum_add_distrib,L]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
    _ ≤ _ := by
      rw [hsum]
      change (2*K+2*D*K)*L + ∑ h : V, term h ≤ _
      nlinarith only [hsum']

/-- If inserting a pair creates another forbidden pair, some vertex
adjacent to its endpoints must already have been chosen. -/
def neighbours (F : Finset (Finset V)) (e : Finset V) : Finset V :=
  ((incident F e).biUnion id) \ e

omit [Fintype V] in
theorem neighbours_card (hF : IsPairSystem F) (he : e.card=2) {K : ℝ}
    (hK : ∀ v, (degree F v : ℝ) ≤ K) : ((neighbours F e).card : ℝ) ≤ 4*K := by
  have hinc : ((incident F e).card : ℝ) ≤ 2*K := by simpa [he] using incident_card F e hK
  have hsub : incident F e ⊆ F := by
    intro f hf
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_filter.mp hv).1
  have hh : ((neighbours F e).card : ℝ) ≤ 2*((incident F e).card : ℝ) := by
    have hcard : (neighbours F e).card ≤ ∑ f ∈ incident F e, f.card :=
      (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_biUnion_le
    have hsum : ∑ f ∈ incident F e, f.card = 2*(incident F e).card := by
      calc
        _ = ∑ _f ∈ incident F e, 2 := Finset.sum_congr rfl (fun f hf => hF f (hsub hf))
        _ = _ := by simp [Nat.mul_comm]
    rw [hsum] at hcard
    exact_mod_cast hcard
  linarith

omit [Fintype V] in
theorem neighbours_avoid_x {x : V} (hF : ∀ f ∈ F, x ∉ f) :
    x ∉ neighbours F e := by
  intro hx
  obtain ⟨f,hf,hxf⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
  obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hf
  exact hF f (Finset.mem_filter.mp hv).1 hxf

def usable (x : V) (F : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  (admissible x F).filter (fun T => Disjoint T e ∧ Independent (F.erase e) (T ∪ e))

omit [Fintype V] in
theorem blocked_neighbour (hF : IsPairSystem F) (he : e ∈ F)
    {T : Finset V} (hI : Independent F T) (_hd : Disjoint T e)
    (hbad : ¬ Independent (F.erase e) (T ∪ e)) :
    ∃ h ∈ neighbours F e, h ∈ T := by
  simp only [Independent] at hbad
  push Not at hbad
  obtain ⟨f,hf,hsub⟩ := hbad
  have hfF := (Finset.mem_erase.mp hf).2
  have hfe : ¬ f ⊆ e := by
    intro h
    exact (Finset.mem_erase.mp hf).1 (Finset.eq_of_subset_of_card_le h (by rw [hF f hfF,hF e he]))
  have hfT := hI f hfF
  obtain ⟨h,hf',hne⟩ : ∃ h ∈ f, h ∉ e := by
    by_contra! H
    exact hfe H
  obtain ⟨v,hfv,hnT⟩ : ∃ v ∈ f, v ∉ T := by
    by_contra! H
    exact hfT H
  have hT := (Finset.mem_union.mp (hsub hf')).resolve_right hne
  have hve := (Finset.mem_union.mp (hsub hfv)).resolve_left hnT
  refine ⟨h,Finset.mem_sdiff.mpr ⟨?_,hne⟩,hT⟩
  exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_biUnion.mpr
    ⟨v,hve,Finset.mem_filter.mpr ⟨hfF,hfv⟩⟩,hf'⟩

theorem sum_blocked (x : V) (hF : IsPairSystem F) (he : e ∈ F)
    (hxF : ∀ f ∈ F, x ∉ f) {K q : ℝ}
    (hq : 0 ≤ q) (hK : ∀ v, (degree F v : ℝ) ≤ K)
    (hvertex : ∀ v ≠ x, a.vertex v ≤ q) :
    ∑ T ∈ (admissible x F \ usable x F e), rho a F e T ≤
      4*K*q * ∑ T ∈ admissible x F, rho a F e T := by
  let A := admissible x F
  let N := neighbours F e
  let r := rho a F e
  let L := ∑ T ∈ A, r T
  have hr (T : Finset V) : 0 ≤ r T := rho_nonneg a F e T
  have hL : 0 ≤ L := Finset.sum_nonneg (fun T _ => hr T)
  have hpoint (T : Finset V) (hT : T ∈ A \ usable x F e) :
      r T ≤ ∑ h ∈ N, if h ∈ T then r T else 0 := by
    obtain ⟨hA,hn⟩ := Finset.mem_sdiff.mp hT
    by_cases hd : Disjoint T e
    · have hbad : ¬ Independent (F.erase e) (T ∪ e) :=
        fun h => hn (Finset.mem_filter.mpr ⟨hA,hd,h⟩)
      obtain ⟨h,hh,hhT⟩ := blocked_neighbour hF he (mem_admissible.mp hA).2 hd hbad
      have hs := Finset.single_le_sum (s:=N) (f:=fun v => if v ∈ T then r T else 0)
        (fun v _ => by split <;> simp [hr]) hh
      simpa [hhT] using hs
    · rw [show r T = 0 from rho_zero_of_not_disjoint a F hd]
      exact Finset.sum_nonneg (fun h _ => by split <;> simp [hr])
  calc
    _ ≤ ∑ T ∈ A \ usable x F e, ∑ h ∈ N, if h ∈ T then r T else 0 :=
      Finset.sum_le_sum hpoint
    _ ≤ ∑ T ∈ A, ∑ h ∈ N, if h ∈ T then r T else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun T _ _ => Finset.sum_nonneg (fun h _ => by split <;> simp [hr]))
    _ = ∑ h ∈ N, ∑ T ∈ A.filter (fun T => h ∈ T), r T := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _h ∈ N, q*L := by
      apply Finset.sum_le_sum
      intro h hh
      have hne : h ≠ x := fun heq => neighbours_avoid_x hxF (heq ▸ hh)
      exact sum_rho_containing a x F e hne hq (hvertex h hne)
    _ = (N.card : ℝ)*(q*L) := by simp
    _ ≤ _ := by
      have hN := neighbours_card hF (hF e he) hK
      have h := mul_le_mul_of_nonneg_right hN (mul_nonneg hq hL)
      simpa only [mul_assoc] using h

end
end TP3.Sharp

