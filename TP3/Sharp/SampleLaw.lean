module

public import TP3.CoreFiniteCardinality
public import TP3.CoreDefinitions

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Identify the outcomes of independent Boolean trials with subsets. -/
def boolEquiv : (V → Bool) ≃ Finset V where
  toFun w := Finset.univ.filter (fun v => w v = true)
  invFun T v := decide (v ∈ T)
  left_inv w := by
    funext v
    cases h : w v <;> simp [h,Finset.mem_filter]
  right_inv T := by
    ext v
    simp

@[simp] theorem mem_boolEquiv (w : V → Bool) (v : V) :
    v ∈ boolEquiv w ↔ w v=true := by simp [boolEquiv]

@[simp] theorem boolEquiv_symm_apply (T : Finset V) (v : V) :
    boolEquiv.symm T v = decide (v ∈ T) := rfl

def trialLaw (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) : FiniteLaw (V → Bool) :=
  FiniteLaw.product fun _ : V => FiniteLaw.bernoulli p hp hp1

def sampleLaw (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) : FiniteLaw (Finset V) where
  prob T := (trialLaw p hp hp1).prob (boolEquiv.symm T)
  nonneg T := (trialLaw p hp hp1).nonneg (boolEquiv.symm T)
  total := by
    rw [Equiv.sum_comp boolEquiv.symm]
    exact (trialLaw (V:=V) p hp hp1).total

theorem sample_event_subset (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset V) :
    (sampleLaw p hp hp1).event (fun T => A ⊆ T) = p^A.card := by
  have he : (sampleLaw p hp hp1).event (fun T => A ⊆ T) =
      (trialLaw p hp hp1).event (fun w => ∀ v ∈ A, w v=true) := by
    rw [← FiniteLaw.mean_indicator, ← FiniteLaw.mean_indicator]
    unfold FiniteLaw.mean
    apply Fintype.sum_equiv boolEquiv.symm
    intro T
    have h : (∀ v ∈ A, boolEquiv.symm T v = true) ↔ A ⊆ T := by
      simp only [boolEquiv_symm_apply,decide_eq_true_eq]
      rfl
    simp only [sampleLaw,h]
  rw [he]
  simpa only [trialLaw,Finset.prod_const] using
    (FiniteLaw.bernoulli_required (fun _ : V => p) (fun _ => hp) (fun _ => hp1) A)

theorem sample_prob (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) (T : Finset V) :
    (sampleLaw p hp hp1.le).prob T =
      (1-p)^(Fintype.card V) * (p/(1-p))^T.card := by
  have h : p=(1-p)*(p/(1-p)) := by field_simp
  change (∏ v : V, if (boolEquiv.symm T) v then p else 1-p) = _
  simp only [boolEquiv_symm_apply,decide_eq_true_eq]
  have hpoint (v : V) :
      (if v ∈ T then p else 1-p) = (1-p)*(if v ∈ T then p/(1-p) else 1) := by
    by_cases hv : v ∈ T
    · rw [ite_eq_left hv,ite_eq_left hv]
      exact h
    · simp only [ite_eq_right hv,mul_one]
  simp_rw [hpoint]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_mem_eq]
  simp only [Finset.prod_const,Finset.card_univ]

theorem sample_mean_card (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (sampleLaw (V:=V) p hp hp1).mean (fun T => (T.card : ℝ)) =
      (Fintype.card V : ℝ)*p := by
  have h := (sampleLaw (V:=V) p hp hp1).mean_card (fun T => T)
  change (sampleLaw p hp hp1).mean (fun T : Finset V => (T.card : ℝ)) =
    ∑ v : V, (sampleLaw p hp hp1).event (fun T => v ∈ T) at h
  rw [h]
  have he (v : V) : (sampleLaw p hp hp1).event (fun T : Finset V => v ∈ T) = p := by
    simpa using sample_event_subset p hp hp1 ({v} : Finset V)
  simp_rw [he]
  simp

theorem sample_mean_edges (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (G : Finset (Finset V)) (hG : IsTripleSystem G) :
    (sampleLaw p hp hp1).mean (fun T => ((induced G T).card : ℝ)) = (G.card : ℝ)*p^3 := by
  have hc (T : Finset V) : ((induced G T).card : ℝ) =
      ∑ e ∈ G, if e ⊆ T then (1:ℝ) else 0 := by
    have hEq : induced G T = G.filter (fun e => e ⊆ T) := by
      ext e
      simp [induced]
    rw [hEq]
    simp
  simp_rw [hc]
  rw [(sampleLaw p hp hp1).mean_sum]
  simp_rw [FiniteLaw.mean_indicator]
  calc
    _ = ∑ e ∈ G, p^e.card := Finset.sum_congr rfl
      (fun e _ => sample_event_subset p hp hp1 e)
    _ = _ := by
      rw [show (∑ e ∈ G, p^e.card) = ∑ _e ∈ G, p^3 from
        Finset.sum_congr rfl (fun e he => by rw [hG e he])]
      simp

/-- Jensen's inequality in the exponential form, applied to the
logarithm of the initial weight. -/
theorem initial_jensen (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (G : Finset (Finset V)) (hG : IsTripleSystem G) (s : ℝ) :
    Real.exp ((Fintype.card V : ℝ)*p*s - (G.card : ℝ)*p^3*Real.log 4) ≤
      (sampleLaw p hp hp1).mean (fun T => Real.exp s ^ T.card *
        (1/4:ℝ)^(induced G T).card) := by
  let μ := sampleLaw (V:=V) p hp hp1
  let X := fun T : Finset V => s*(T.card : ℝ) + (-Real.log 4)*((induced G T).card : ℝ)
  have hmean : μ.mean X = (Fintype.card V : ℝ)*p*s-(G.card : ℝ)*p^3*Real.log 4 := by
    unfold X
    rw [μ.mean_add, μ.mean_mul_const, μ.mean_mul_const]
    dsimp only [μ]
    rw [sample_mean_card,sample_mean_edges p hp hp1 G hG]
    ring
  have hj : Real.exp (μ.mean X) ≤ μ.mean (fun T => Real.exp (X T)) := by
    simpa only [FiniteLaw.mean,smul_eq_mul] using
      convexOn_exp.map_sum_le (t:=Finset.univ) (w:=μ.prob) (p:=X)
        (fun T _ => μ.nonneg T) μ.total (fun T _ => Set.mem_univ _)
  rw [← hmean]
  refine hj.trans_eq ?_
  apply Finset.sum_congr rfl
  intro T _
  congr 1
  change Real.exp (s*(T.card:ℝ) + (-Real.log 4)*((induced G T).card:ℝ)) = _
  rw [Real.exp_add,mul_comm s,Real.exp_nat_mul,
    mul_comm (-Real.log 4),Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<4)]
  norm_num

end
end TP3.Sharp

