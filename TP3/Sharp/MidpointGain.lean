module

public import TP3.Sharp.Influence
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : Finset (Finset V)} (a : Factors G)

omit [Fintype V] in
/-- Count the newly allowed set after inserting e. Only bonuses for
affected pairs can decrease; each bonus has a small relative change. -/
theorem augmented_insert_lower (F : Finset (Finset V)) {e T : Finset V}
    (he : e ∈ F) (hne : e.Nonempty) (ht : Disjoint T e) {q : ℝ}
    (hr : ∀ f ∈ F, a.insertRatio T f ≤ q^2) :
    rho a F e T * (1 - (q^2/2) * ((affected G F e T).card : ℝ)) ≤
      augmented a (F.erase e) (T ∪ e) := by
  let A := fun f => (1+a.insertRatio T f/4)^2
  let B := fun f => if f=e then 1 else (1+a.insertRatio (T∪e) f/4)^2
  let E := fun f => if f ∈ affected G F e T then q^2/2 else 0
  have ha (f : Finset V) : 0 ≤ A f := sq_nonneg _
  have hb (f : Finset V) : 1 ≤ B f := by
    dsimp [B]
    split
    · exact le_rfl
    · nlinarith [a.insertRatio_nonneg (T∪e) f, sq_nonneg (a.insertRatio (T∪e) f)]
  have hab (f : Finset V) : B f ≤ A f := by
    dsimp [A,B]
    split
    · nlinarith [a.insertRatio_nonneg T f, sq_nonneg (a.insertRatio T f)]
    · apply pow_le_pow_left₀
      · linarith [a.insertRatio_nonneg (T∪e) f]
      · linarith [a.ratio_anti (e:=f) (S:=T) (T:=T∪e) Finset.subset_union_left]
  have heq (f : Finset V) (hf : f ∈ F) (hn : f ∉ affected G F e T) : B f = A f := by
    have hnot : ¬ (¬Disjoint e f ∨
        ∃ g ∈ G, g ⊆ T ∪ e ∪ f ∧ ¬ Disjoint g e ∧ ¬ Disjoint g f) :=
      fun h => hn (Finset.mem_filter.mpr ⟨hf,h⟩)
    have hfdis : Disjoint e f := by tauto
    have hfe : f ≠ e := by
      intro hh
      subst f
      obtain ⟨v,hv⟩ := hne
      exact Finset.disjoint_left.mp hfdis hv hv
    have hcross : ∀ g ∈ G, g ⊆ T ∪ e ∪ f → Disjoint g e ∨ Disjoint g f := by
      intro g hg hsub
      by_contra! h
      exact hnot (Or.inr ⟨g,hg,hsub,h.1,h.2⟩)
    simp [A,B,hfe,a.ratio_eq_of_no_cross ht hfdis hcross]
  have hstep (f : Finset V) (hf : f ∈ F) : A f-B f ≤ E f*A f := by
    dsimp [E]
    split
    · calc
        _ ≤ A f-1 := by linarith [hb f]
        _ ≤ A f*(a.insertRatio T f/2) := bonus_sq_loss (a.insertRatio_nonneg T f)
        _ ≤ _ := by
          rw [mul_comm (q^2/2)]
          exact mul_le_mul_of_nonneg_left (by linarith [hr f hf]) (ha f)
    · rw [heq f hf ‹f ∉ affected G F e T›]
      simp
  have h := prod_loss F A B E (fun f _ => ha f)
    (fun f _ => (by linarith [hb f])) (fun f _ => hab f)
    (fun f _ => by dsimp [E]; split <;> positivity) hstep
  have hsum : ∑ f ∈ F, E f = (q^2/2)*((affected G F e T).card : ℝ) := by
    dsimp [E]
    rw [← Finset.sum_filter]
    have hf : F.filter (fun f => f ∈ affected G F e T) = affected G F e T := by
      ext f
      simp only [Finset.mem_filter,affected]
      tauto
    rw [hf]
    simp [mul_comm]
  rw [hsum] at h
  have hprod : (∏ f ∈ F, B f) =
      ∏ f ∈ F.erase e, (1+a.insertRatio (T∪e) f/4)^2 := by
    rw [← Finset.insert_erase he, Finset.prod_insert (Finset.notMem_erase _ _)]
    simp only [B,ite_eq_left rfl,one_mul,Finset.erase_insert (Finset.notMem_erase _ _)]
    apply Finset.prod_congr rfl
    intro f hf
    simp [(Finset.mem_erase.mp hf).1]
  have hm := mul_le_mul_of_nonneg_left
    (show (∏ f ∈ F, A f) * (1 - (q^2/2)*((affected G F e T).card : ℝ)) ≤
        ∏ f ∈ F, B f by linarith only [h])
    (mul_nonneg (a.weight_nonneg T) (a.insertRatio_nonneg T e))
  rw [hprod] at hm
  rw [rho,augmented_eq,augmented_eq,a.weight_union ht]
  dsimp [A] at hm
  convert hm using 1
  ring

/-- Allowing any pair of sufficiently small conflict degree increases the
potential. The constants are deliberately generous. -/
theorem potential_allow (x : V) (F : Finset (Finset V)) {e : Finset V}
    (he : e ∈ F) (hF : IsPairSystem F) (hFx : ∀ f ∈ F, x ∉ f)
    (hG : IsTripleSystem G) {d D K q : ℝ} (hK0 : 0 ≤ K) (hq : 0 ≤ q)
    (hvertex : ∀ v ≠ x, a.vertex v ≤ q)
    (hK : ∀ v, (degree F v : ℝ) ≤ K)
    (hD : ∀ f : Finset V, f.card=2 → ((completions G f).card : ℝ) ≤ D)
    (hd : ∀ v, (degree G v : ℝ) ≤ d)
    (hc : ((conflict G F e).card : ℝ) ≤ 2*D*K)
    (hsmall : 8*K*q + q^2*K*(2+4*D+6*d*q) ≤ 1) :
    potential a x F ≤ potential a x (F.erase e) := by
  let A := admissible x F
  let F' := F.erase e
  let Q := usable x F e
  let r := rho a F e
  let L := ∑ T ∈ A, r T
  let err := fun T => (q^2/2)*((affected G F e T).card : ℝ)
  have hr (T : Finset V) : 0 ≤ r T := rho_nonneg a F e T
  have hL : 0 ≤ L := Finset.sum_nonneg (fun T _ => hr T)
  have hQ : Q ⊆ A := Finset.filter_subset _ _
  have herr (T : Finset V) : 0 ≤ err T := mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have hne : e.Nonempty := Finset.card_pos.mp (by rw [hF e he]; decide)
  have hrbound (T f : Finset V) (hf : f ∈ F) : a.insertRatio T f ≤ q^2 := by
    simpa only [hF f hf] using a.ratio_le_pow T f hq
      (fun v hv => hvertex v (fun h => hFx f hf (h ▸ hv)))
  have hsplit : A = (admissible x F').filter (fun T => ¬ e ⊆ T) := by
    rw [← admissible_insert]
    dsimp [A,F']
    rw [Finset.insert_erase he]
  have hold : (∑ T ∈ A, augmented a F' T) ≥ potential a x F - L/2 := by
    have h := Finset.sum_le_sum (s:=A)
      (f:=fun T => augmented a F T-augmented a F' T) (g:=fun T => r T/2)
      (fun T _ => augmented_erase_loss a F he T)
    rw [Finset.sum_sub_distrib, ← Finset.sum_div] at h
    change potential a x F - _ ≤ L/2 at h
    linarith
  have hinsert : (∑ T ∈ Q, augmented a F' (T∪e)) ≤
      ∑ U ∈ (admissible x F').filter (fun U => e ⊆ U), augmented a F' U := by
    apply Finset.sum_le_sum_of_injOn (fun T => T∪e)
    · intro T ht U hu heq
      change T ∪ e = U ∪ e at heq
      have h1 : Disjoint T e := ((Finset.mem_filter.mp ht).2).1
      have h2 : Disjoint U e := ((Finset.mem_filter.mp hu).2).1
      apply Finset.Subset.antisymm
      · intro v hv
        have hv' : v ∈ U ∪ e := heq ▸ Finset.mem_union_left _ hv
        exact (Finset.mem_union.mp hv').resolve_right (Finset.disjoint_left.mp h1 hv)
      · intro v hv
        have hv' : v ∈ T ∪ e := heq.symm ▸ Finset.mem_union_left _ hv
        exact (Finset.mem_union.mp hv').resolve_right (Finset.disjoint_left.mp h2 hv)
    · intro U hu
      obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hA,_,hind⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨mem_admissible.mpr
        ⟨Finset.mem_union_left _ (mem_admissible.mp hA).1,hind⟩,
        Finset.subset_union_right⟩
    · exact fun _ _ => le_rfl
    · exact fun U _ _ => augmented_nonneg _ _ _
  have htotal : (∑ T ∈ A, augmented a F' T) +
      (∑ T ∈ Q, augmented a F' (T∪e)) ≤ potential a x F' := by
    have h := Finset.sum_filter_add_sum_filter_not (admissible x F')
      (fun T => e ⊆ T) (augmented a F')
    rw [← hsplit] at h
    exact (add_le_add_right hinsert _).trans_eq (by
      rw [add_comm]; exact h)
  have hnew : ∑ T ∈ Q, r T*(1-err T) ≤ ∑ T ∈ Q, augmented a F' (T∪e) :=
    Finset.sum_le_sum (fun T ht =>
      augmented_insert_lower a F he hne ((Finset.mem_filter.mp ht).2).1
        (hrbound T))
  have hblock : ∑ T ∈ A \ Q, r T ≤ 4*K*q*L := sum_blocked a x hF he hFx hq hK hvertex
  have hpart : (∑ T ∈ Q, r T) + (∑ T ∈ A\Q, r T) = L := by
    dsimp [L]
    rw [add_comm, Finset.sum_sdiff hQ]
  have hErrAll : ∑ T ∈ A, r T*err T ≤ (q^2/2)*(K*(2+4*D+6*d*q)*L) := by
    have h := weighted_affected a x hG (hF e he) (hFx e he) hK0 hq hK hD hd hvertex hc
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ q^2/2 by positivity)
    rw [Finset.mul_sum] at h'
    calc
      _ = ∑ T ∈ A, (q^2/2)*(r T*((affected G F e T).card : ℝ)) := by
        apply Finset.sum_congr rfl
        intro T _
        dsimp [err]
        ring
      _ ≤ _ := h'
  have hErr : ∑ T ∈ Q, r T*err T ≤ (q^2/2)*(K*(2+4*D+6*d*q)*L) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hQ
      (fun T _ _ => mul_nonneg (hr T) (herr T))).trans hErrAll
  have hrec : L/2 ≤ ∑ T ∈ Q, augmented a F' (T∪e) := by
    rw [show (fun T => r T*(1-err T)) = fun T => r T-r T*err T from by
      funext T; ring, Finset.sum_sub_distrib] at hnew
    have hnum := mul_le_mul_of_nonneg_right hsmall hL
    nlinarith only [hpart,hblock,hErr,hnew,hnum]
  linarith only [hold,hrec,htotal]

theorem potential_le_empty (x : V) (M : Finset (Finset V))
    (hM : IsPairSystem M) (hMx : ∀ f ∈ M, x ∉ f)
    (hG : IsTripleSystem G) {d D K q : ℝ}
    (hK0 : 0 ≤ K) (hq : 0 ≤ q)
    (hvertex : ∀ v ≠ x, a.vertex v ≤ q)
    (hK : ∀ v, (degree M v : ℝ) ≤ K)
    (hD : ∀ f : Finset V, f.card=2 → ((completions G f).card : ℝ) ≤ D)
    (hd : ∀ v, (degree G v : ℝ) ≤ d)
    (hsmall : 8*K*q+q^2*K*(2+4*D+6*d*q) ≤ 1) :
    potential a x M ≤ potential a x ∅ := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases hm : M = ∅
    · rw [hm]
    · have hne := Finset.nonempty_iff_ne_empty.mpr hm
      obtain ⟨e,he,hc⟩ := exists_low_conflict hG hM hne hK0
        (fun f hf => hD f (hM f hf)) hK
      have hs := Finset.erase_subset e M
      exact (potential_allow a x M he hM hMx hG hK0 hq hvertex hK hD hd hc hsmall).trans
        (ih (M.erase e) (Finset.erase_ssubset he) (fun f hf => hM f (hs hf))
          (fun f hf => hMx f (hs hf))
          (fun v => (by exact_mod_cast degree_mono hs v :
            (degree (M.erase e) v : ℝ) ≤ degree M v).trans (hK v)))

/-- Midpoint inequality for the three weights used in the paper,
with slightly looser constants in the sufficient numerical condition. -/
theorem midpoint (x : V) (M : Finset (Finset V))
    (hM : IsPairSystem M) (hMx : ∀ f ∈ M, x ∉ f)
    (hG : IsTripleSystem G) {d D K q : ℝ} (hK0 : 0 ≤ K) (hq : 0 ≤ q)
    (hvertex : ∀ v ≠ x, a.vertex v ≤ q)
    (hK : ∀ v, (degree M v : ℝ) ≤ K)
    (hD : ∀ f : Finset V, f.card=2 → ((completions G f).card : ℝ) ≤ D)
    (hd : ∀ v, (degree G v : ℝ) ≤ d)
    (hsmall : 8*K*q+q^2*K*(2+4*D+6*d*q) ≤ 1) :
    softSum a x M ^ 2 ≤ avoidSum a x M * avoidSum a x ∅ := by
  have h := potential_le_empty a x M hM hMx hG hK0 hq hvertex hK hD hd hsmall
  rw [potential_empty] at h
  exact (soft_sq_le a x M (fun f hf => ⟨hMx f hf,
    Finset.card_pos.mp (by rw [hM f hf]; decide)⟩)).trans
      (mul_le_mul_of_nonneg_left h (avoidSum_nonneg a x M))

end
end TP3.Sharp

