module

public import TP3.Sharp.MidpointUpper

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Control the loss of a product by summing the relative losses of
its individual factors. This also works when some factors vanish. -/
theorem prod_loss {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (f g err : ι → ℝ) (hf : ∀ i ∈ A, 0 ≤ f i) (hg : ∀ i ∈ A, 0 ≤ g i)
    (hle : ∀ i ∈ A, g i ≤ f i) (herr : ∀ i ∈ A, 0 ≤ err i)
    (hstep : ∀ i ∈ A, f i - g i ≤ err i * f i) :
    (∏ i ∈ A, f i) - ∏ i ∈ A, g i ≤
      (∏ i ∈ A, f i) * ∑ i ∈ A, err i := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hiA := Finset.mem_insert_self i A
    have sub : A ⊆ insert i A := Finset.subset_insert _ _
    have h := ih (fun j hj => hf j (sub hj)) (fun j hj => hg j (sub hj))
      (fun j hj => hle j (sub hj)) (fun j hj => herr j (sub hj))
      (fun j hj => hstep j (sub hj))
    have hprod : (∏ j ∈ A, g j) ≤ ∏ j ∈ A, f j :=
      Finset.prod_le_prod₀ (fun j hj => hg j (sub hj)) (fun j hj => hle j (sub hj))
    have hpos : 0 ≤ ∏ j ∈ A, g j := Finset.prod_nonneg (fun j hj => hg j (sub hj))
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    calc
      _ = f i * ((∏ j ∈ A, f j) - ∏ j ∈ A, g j) +
          (∏ j ∈ A, g j) * (f i - g i) := by ring
      _ ≤ f i * ((∏ j ∈ A, f j) * ∑ j ∈ A, err j) +
          (∏ j ∈ A, g j) * (err i * f i) := add_le_add
        (mul_le_mul_of_nonneg_left h (hf i hiA))
        (mul_le_mul_of_nonneg_left (hstep i hiA) hpos)
      _ ≤ f i * ((∏ j ∈ A, f j) * ∑ j ∈ A, err j) +
          (∏ j ∈ A, f j) * (err i * f i) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_right hprod (mul_nonneg (herr i hiA) (hf i hiA))) _
      _ = _ := by ring

theorem bonus_sq_loss {r : ℝ} (hr : 0 ≤ r) :
    (1+r/4)^2 - 1 ≤ (1+r/4)^2 * (r/2) := by
  nlinarith only [sq_nonneg r, mul_nonneg hr (sq_nonneg r)]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : Finset (Finset V)} (a : Factors G)

def rho (F : Finset (Finset V)) (e T : Finset V) : ℝ :=
  augmented a F T * a.insertRatio T e

omit [Fintype V] in
theorem rho_nonneg (F : Finset (Finset V)) (e T : Finset V) :
    0 ≤ rho a F e T := mul_nonneg (augmented_nonneg _ _ _) (a.insertRatio_nonneg _ _)

omit [Fintype V] in
theorem rho_zero_of_not_disjoint (F : Finset (Finset V)) {e T : Finset V}
    (hd : ¬ Disjoint T e) : rho a F e T = 0 := by
  simp [rho,Factors.insertRatio,hd]

omit [Fintype V] in
theorem augmented_eq (F : Finset (Finset V)) (T : Finset V) :
    augmented a F T = a.weight T * ∏ f ∈ F, (1 + a.insertRatio T f / 4)^2 := by
  simp [augmented,bonus,Finset.prod_pow]

omit [Fintype V] in
theorem augmented_erase_loss (F : Finset (Finset V)) {e : Finset V}
    (he : e ∈ F) (T : Finset V) :
    augmented a F T - augmented a (F.erase e) T ≤ rho a F e T / 2 := by
  have hp : augmented a F T = augmented a (F.erase e) T * (1+a.insertRatio T e/4)^2 := by
    rw [augmented_eq, augmented_eq]
    rw [← Finset.insert_erase he, Finset.prod_insert (Finset.notMem_erase _ _)]
    simp only [Finset.erase_insert (Finset.notMem_erase _ _)]
    ring
  rw [rho,hp]
  calc
    _ = augmented a (F.erase e) T * ((1+a.insertRatio T e/4)^2 - 1) := by ring
    _ ≤ augmented a (F.erase e) T * ((1+a.insertRatio T e/4)^2 * (a.insertRatio T e/2)) :=
      mul_le_mul_of_nonneg_left (bonus_sq_loss (a.insertRatio_nonneg _ _))
        (augmented_nonneg _ _ _)
    _ = _ := by ring

omit [Fintype V] in
theorem rho_erase_bound (F : Finset (Finset V)) (e T : Finset V)
    {h : V} (hh : h ∈ T) {q : ℝ} (hq : 0 ≤ q) (hv : a.vertex h ≤ q) :
    rho a F e T ≤ q * rho a F e (T.erase h) := by
  have h1 := a.weight_erase_bound T hh hq hv
  have h2 := bonus_anti a F (Finset.erase_subset h T)
  have h3 := a.ratio_anti (e:=e) (Finset.erase_subset h T)
  have hb2 := pow_le_pow_left₀ (bonus_nonneg a F T) h2 2
  unfold rho augmented
  calc
    _ ≤ (q*a.weight (T.erase h) * bonus a F (T.erase h)^2) *
        a.insertRatio (T.erase h) e :=
      mul_le_mul (mul_le_mul h1 hb2 (sq_nonneg _)
        (mul_nonneg hq (a.weight_nonneg _)))
        h3 (a.insertRatio_nonneg _ _) (mul_nonneg
          (mul_nonneg hq (a.weight_nonneg _)) (sq_nonneg _))
    _ = _ := by ring

theorem sum_rho_containing (x : V) (F : Finset (Finset V)) (e : Finset V)
    {h : V} (hh : h ≠ x) {q : ℝ} (hq : 0 ≤ q) (hv : a.vertex h ≤ q) :
    ∑ T ∈ (admissible x F).filter (fun T => h ∈ T), rho a F e T ≤
      q * ∑ T ∈ admissible x F, rho a F e T := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum_of_injOn (fun T => T.erase h)
  · intro U hU W hW heq
    change U.erase h = W.erase h at heq
    have hu := (Finset.mem_filter.mp hU).2
    have hw := (Finset.mem_filter.mp hW).2
    calc
      U = insert h (U.erase h) := (Finset.insert_erase hu).symm
      _ = insert h (W.erase h) := by rw [heq]
      _ = W := Finset.insert_erase hw
  · intro T hT
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hx,hi⟩ := mem_admissible.mp (Finset.mem_filter.mp hU).1
    exact mem_admissible.mpr ⟨Finset.mem_erase.mpr ⟨hh.symm,hx⟩,
      independent_mono hi (Finset.erase_subset _ _)⟩
  · intro T hT
    exact rho_erase_bound a F e T (Finset.mem_filter.mp hT).2 hq hv
  · exact fun T _ _ => mul_nonneg hq (rho_nonneg a F e T)

end
end TP3.Sharp

