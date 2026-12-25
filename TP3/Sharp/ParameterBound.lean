module

public import TP3.Sharp.PairSteps
public import TP3.Sharp.SampleLaw

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : Finset (Finset V)) (owner : Finset V → V)

theorem initial_partition (p z : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) (hz : 1 ≤ z) :
    let u := p/(1-p)
    let hu : 0 ≤ u := div_nonneg hp (by linarith)
    (1-p)^Fintype.card V * partition G (processedFactors G owner u z hu hz ∅) =
      (sampleLaw p hp hp1.le).mean (fun T => z^T.card*(1/4:ℝ)^(induced G T).card) := by
  let u := p/(1-p)
  have hu : 0 ≤ u := div_nonneg hp (by linarith)
  change (1-p)^Fintype.card V * partition G (processedFactors G owner u z hu hz ∅) = _
  unfold partition FiniteLaw.mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [sample_prob p hp hp1 T]
  simp only [Factors.weight,processedFactors,Finset.notMem_empty,ite_false,Finset.prod_const,mul_pow]
  dsimp [u]
  ring

theorem final_weight (u z : ℝ) (hu : 0 ≤ u) (hz : 1 ≤ z) (T : Finset V) :
    (processedFactors G owner u z hu hz Finset.univ).weight T =
      if Independent G T then (u*z^2)^T.card else 0 := by
  simp only [Factors.weight,processedFactors,Finset.mem_univ,ite_true,Finset.prod_const]
  by_cases hI : Independent G T
  · have hh : induced G T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heG,heT⟩ := Finset.mem_filter.mp he
      exact hI e heG heT
    simp [hh,hI]
  · have hh : (induced G T).Nonempty := by
      simp only [Independent] at hI
      push Not at hI
      obtain ⟨e,he,hsub⟩ := hI
      exact ⟨e,Finset.mem_filter.mpr ⟨he,hsub⟩⟩
    rw [ite_eq_right hI,zero_pow hh.card_ne_zero,mul_zero]

theorem final_partition (F : Finset (Finset V)) (p z : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hz : 1 ≤ z) :
    let u := p/(1-p)
    let hu : 0 ≤ u := div_nonneg hp (by linarith)
    (1-p)^Fintype.card V * restrictSum (processedFactors G owner u z hu hz Finset.univ) F =
      (sampleLaw p hp hp1.le).mean
      (fun T => if Independent G T ∧ Independent F T then (z^2)^T.card else 0) := by
  let u := p/(1-p)
  have hu : 0 ≤ u := div_nonneg hp (by linarith)
  change (1-p)^Fintype.card V * restrictSum (processedFactors G owner u z hu hz Finset.univ) F = _
  unfold restrictSum FiniteLaw.mean
  rw [Finset.mul_sum]
  have hf : avoiding F = Finset.univ.filter (Independent F) := rfl
  rw [hf,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  rw [final_weight G owner, sample_prob p hp hp1 T]
  by_cases h1 : Independent G T <;> by_cases h2 : Independent F T <;>
    simp only [h1,h2,ite_true,ite_false,and_true,and_false,false_and,mul_zero,mul_pow]
  dsimp [u]
  ring

theorem one_add_pow_le_exp (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    (1+u)^n ≤ Real.exp ((n:ℝ)*u) := by
  rw [Real.exp_nat_mul]
  rw [add_comm 1 u]
  exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp u) n

/-- Combine the initial expectation, the two successive restrictions,
and the final large independent set. This statement is parameterized
only to separate the combinatorial proof from elementary estimates. -/
theorem independence_from_parameters (H : Finset (Finset V))
    (hH : IsTripleSystem H) (hfree : ¬ HasTightPath H) [Nonempty V]
    {d D p s : ℝ} (hd : ∀ v, (degree H v : ℝ) ≤ d)
    (hD : 0 < D) (hp : 0 < p) (hp1 : p ≤ 1/2) (hs : 12 ≤ s)
    (hinit : d*p^2*Real.log 4 ≤ 3*s/2)
    (hheavy : d*((p/(1-p))*(Real.exp s)^2)^2 ≤ D*p)
    (hsmall : let q := (p/(1-p))*(Real.exp s)^2
      16*q+2*q^2*(2+4*D+6*d*q) ≤ 1) :
    ∃ S : Finset V, Independent H S ∧ (Fintype.card V : ℝ)*p/8 ≤ S.card := by
  let n : ℝ := Fintype.card V
  let z := Real.exp s
  let u := p/(1-p)
  let q := u*z^2
  let G' := low H D
  let F := heavy H D
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hs0 : 0 < s := by linarith
  have hz : 1 ≤ z := Real.one_le_exp hs0.le
  have hp' : p < 1 := by linarith
  have hu : 0 ≤ u := div_nonneg hp.le (by linarith)
  have hq : 0 ≤ q := mul_nonneg hu (sq_nonneg _)
  have hu2 : u ≤ 2*p := by
    dsimp [u]
    apply (div_le_iff₀ (by linarith : 0<1-p)).mpr
    nlinarith [mul_nonneg hp.le (show 0 ≤ 1-2*p by linarith)]
  have hGH := low_subset H D
  have hG : IsTripleSystem G' := fun e he => hH e (hGH he)
  obtain ⟨own,hown⟩ := exists_assignment hH
  have hownG : ∀ g ∈ G', own g ∈ g := fun g hg => (hown g (hGH hg)).1
  have hD' : ∀ f : Finset V, f.card=2 → ((completions G' f).card : ℝ) ≤ D :=
    low_codegree H hD.le
  have hd' (v : V) : (degree G' v : ℝ) ≤ d :=
    (by exact_mod_cast degree_mono hGH v : (degree G' v : ℝ) ≤ degree H v).trans (hd v)
  have hK (x v : V) : (degree (assigned G' own x) v : ℝ) ≤ 2 := by
    exact_mod_cast assigned_degree hH hfree hGH own hown x v
  have hnum : 8*(2:ℝ)*q+q^2*2*(2+4*D+6*d*q) ≤ 1 := by
    change 16*q+2*q^2*(2+4*D+6*d*q)≤1 at hsmall
    nlinarith only [hsmall]
  let a₀ := processedFactors G' own u z hu hz ∅
  let a₁ := processedFactors G' own u z hu hz Finset.univ
  have hfirst : partition G' a₀ ≤ (1+u)^Fintype.card V * partition G' a₁ := by
    simpa only [Finset.card_univ,a₀,a₁] using
      process_all G' own hG hownG u z hu hz Finset.univ (by norm_num : (0:ℝ)≤2)
        hK hD' hd' hnum
  have hv (v : V) : a₁.vertex v ≤ q := by simp [a₁,processedFactors,q]
  have hsecond := restrict_all a₁ F (heavy_pairs H D) hq hv
  let M := sampleLaw (V:=V) p hp.le hp'.le
  let W := fun T : Finset V => if Independent G' T ∧ Independent F T then (z^2)^T.card else 0
  let normal := (1-p)^Fintype.card V
  have hnrm : 0 ≤ normal := pow_nonneg (by linarith) _
  have hweights : normal * partition G' a₀ ≤
      (1+u)^Fintype.card V * (1+q^2)^F.card * (M.mean W) := by
    have h := hfirst.trans (mul_le_mul_of_nonneg_left hsecond (by positivity))
    have h' := mul_le_mul_of_nonneg_left h hnrm
    have heq : normal*restrictSum a₁ F = M.mean W :=
      final_partition G' own F p z hp.le hp' hz
    calc
      _ ≤ normal*((1+u)^Fintype.card V*((1+q^2)^F.card*restrictSum a₁ F)) := h'
      _ = _ := by rw [← heq]; ring
  have hdegSum : 3*(H.card : ℝ) ≤ n*d := by
    have h := Finset.sum_le_sum (s:=(Finset.univ : Finset V))
      (f:=fun v => (degree H v : ℝ)) (g:=fun _ => d) (fun v _ => hd v)
    have hsum : ∑ v : V, (degree H v : ℝ) = 3*(H.card : ℝ) := by
      exact_mod_cast sum_degree_triples hH
    rw [hsum] at h
    simpa [n] using h
  have hGcard : 3*(G'.card : ℝ) ≤ n*d := by
    have h := (by exact_mod_cast Finset.card_le_card hGH : (G'.card : ℝ) ≤ H.card)
    linarith
  have hcostG : (G'.card : ℝ)*p^3*Real.log 4 ≤ n*p*s/2 := by
    have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hGcard (show 0 ≤ p^3*Real.log 4 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hinit (mul_nonneg hn hp.le)
    nlinarith only [h1,h2]
  have hinitial : Real.exp (n*p*s/2) ≤ normal*partition G' a₀ := by
    have h := initial_jensen p hp.le hp'.le G' hG s
    have hi := Real.exp_le_exp.mpr (show n*p*s/2 ≤ n*p*s-(G'.card : ℝ)*p^3*Real.log 4 by linarith)
    exact hi.trans (h.trans_eq (initial_partition G' own p z hp.le hp' hz).symm)
  have hFcard : (F.card : ℝ)*D ≤ n*d := (heavy_card H hH D).trans hdegSum
  have hFcost : (F.card : ℝ)*q^2 ≤ n*p := by
    have h1 := mul_le_mul_of_nonneg_right hFcard (sq_nonneg q)
    have h2 := mul_le_mul_of_nonneg_left (show d*q^2≤D*p from hheavy) hn
    have h3 : (F.card : ℝ)*q^2*D ≤ (n*p)*D := by nlinarith only [h1,h2]
    exact le_of_mul_le_mul_right h3 hD
  have hcost : n*u + (F.card : ℝ)*q^2 ≤ 3*n*p := by nlinarith [mul_le_mul_of_nonneg_left hu2 hn]
  have hW (T : Finset V) : 0 ≤ W T := by
    dsimp [W]
    split <;> positivity
  have hmean : 0 ≤ M.mean W := M.mean_nonneg hW
  have hfactor : (1+u)^Fintype.card V * (1+q^2)^F.card ≤ Real.exp (3*n*p) := by
    calc
      _ ≤ Real.exp (n*u)*Real.exp ((F.card : ℝ)*q^2) :=
        mul_le_mul (one_add_pow_le_exp u hu _) (one_add_pow_le_exp _ (sq_nonneg q) _)
          (by positivity) (Real.exp_pos _).le
      _ = Real.exp (n*u+(F.card : ℝ)*q^2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hcost
  have hfinal : Real.exp (n*p*s/2) ≤ Real.exp (3*n*p)*(M.mean W) :=
    hinitial.trans (hweights.trans (mul_le_mul_of_nonneg_right hfactor hmean))
  have hmpos : 0 < M.mean W := by
    by_contra! hnpos
    have hh := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (3*n*p)).le hnpos
    exact (not_lt_of_ge (hfinal.trans hh)) (Real.exp_pos _)
  obtain ⟨S,_,hS⟩ := M.exists_support_ge_mean W
  have hSpos := hmpos.trans_le hS
  have hind : Independent G' S ∧ Independent F S := by
    by_contra h
    have : W S = 0 := by exact ite_eq_right h
    rw [this] at hSpos
    exact lt_irrefl _ hSpos
  refine ⟨S,low_and_heavy_independent hind.1 hind.2,?_⟩
  have hSW : M.mean W ≤ z^(2*S.card) := by
    simpa [W,hind,pow_mul] using hS
  have hlast : Real.exp (n*p*s/2) ≤ Real.exp (3*n*p)*Real.exp (((2*S.card:ℕ):ℝ)*s) := by
    rw [Real.exp_nat_mul]
    exact hfinal.trans (mul_le_mul_of_nonneg_left hSW (Real.exp_pos _).le)
  rw [← Real.exp_add] at hlast
  have h := Real.exp_le_exp.mp hlast
  have h' : n*p*s/4 ≤ ((S.card : ℝ)*2)*s := by
    push_cast at h
    nlinarith only [h,mul_nonneg (mul_nonneg hn hp.le) (show 0 ≤ s-12 by linarith)]
  apply (le_of_mul_le_mul_right (show (n*p/8)*s ≤ (S.card:ℝ)*s by linarith only [h']) hs0)

end
end TP3.Sharp

