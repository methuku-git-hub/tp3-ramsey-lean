module

public import TP3.Sharp.ParameterBound

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section

/-- The manuscript's parameter choice written in terms of s = (log d)/20.
Integer powers are convenient for the finite arithmetic estimates. -/
def samplingProbability (s : ℝ) : ℝ := Real.sqrt s/(100*(Real.exp s)^10)

theorem scale_estimates (s : ℝ) (hs : 100 ≤ s) :
    let z := Real.exp s
    let d := z^20
    let D := z^15
    let p := samplingProbability s
    let q := (p/(1-p))*z^2
    0 < D ∧ 0 < p ∧ p ≤ 1/2 ∧ d*p^2*Real.log 4 ≤ 3*s/2 ∧
      d*q^2 ≤ D*p ∧ 16*q+2*q^2*(2+4*D+6*d*q) ≤ 1 := by
  let z := Real.exp s
  let d := z^20
  let D := z^15
  let p := samplingProbability s
  let q := (p/(1-p))*z^2
  change 0 < D ∧ 0 < p ∧ p ≤ 1/2 ∧ d*p^2*Real.log 4 ≤ 3*s/2 ∧
      d*q^2 ≤ D*p ∧ 16*q+2*q^2*(2+4*D+6*d*q) ≤ 1
  have hs0 : 0 < s := by linarith
  have hz : 0 < z := Real.exp_pos _
  have hz1 : 1 ≤ z := Real.one_le_exp hs0.le
  have hD1 : 1 ≤ D := one_le_pow₀ hz1
  have hd0 : 0 ≤ d := by positivity
  have hD0 : 0 < D := by positivity
  have hsz : s ≤ z := by linarith [Real.add_one_le_exp s]
  have hroot : Real.sqrt s ≤ z := by
    apply Real.sqrt_le_left hz.le |>.mpr
    have hh := mul_le_mul_of_nonneg_left hz1 hz.le
    nlinarith only [hh,hsz]
  have hz8 : z ≤ z^8 := by
    simpa using pow_le_pow_right₀ hz1 (by decide : 1≤8)
  have hz10 : z ≤ z^10 := by
    simpa using pow_le_pow_right₀ hz1 (by decide : 1≤10)
  have hp : 0 < p := div_pos (Real.sqrt_pos.2 hs0) (by positivity)
  have hp100 : p ≤ 1/100 := by
    dsimp [p,samplingProbability]
    apply (div_le_iff₀ (by positivity : 0 < 100*(Real.exp s)^10)).mpr
    change Real.sqrt s ≤ 1/100*(100*z^10)
    nlinarith only [hroot.trans hz10]
  have hp1 : p ≤ 1/2 := by linarith
  have hpz : p*z^10 = Real.sqrt s/100 := by
    dsimp [p,samplingProbability,z]
    field_simp
  have hp_sq : p^2*d = s/10000 := by
    calc
      p^2*d = (p*z^10)^2 := by dsimp [d]; ring
      _ = s/10000 := by rw [hpz,div_pow,Real.sq_sqrt hs0.le]; norm_num
  have hinit : d*p^2*Real.log 4 ≤ 3*s/2 := by
    have hlog : Real.log 4 ≤ 4 := Real.log_le_self (by norm_num)
    rw [mul_comm d (p^2),hp_sq]
    have h := mul_le_mul_of_nonneg_left hlog (show 0≤s/10000 by positivity)
    linarith
  have hu : p/(1-p) ≤ 2*p := by
    apply (div_le_iff₀ (by linarith : 0 < 1-p)).mpr
    nlinarith [mul_nonneg hp.le (show 0≤1-2*p by linarith)]
  have hq0 : 0 ≤ q := mul_nonneg (div_nonneg hp.le (by linarith)) (sq_nonneg _)
  have hq : q ≤ 2*p*z^2 := mul_le_mul_of_nonneg_right hu (sq_nonneg z)
  have hp2 : p*z^2 ≤ 1/100 := by
    apply le_of_mul_le_mul_right _ (pow_pos hz 8)
    calc
      _ = p*z^10 := by ring
      _ = Real.sqrt s/100 := hpz
      _ ≤ _ := by nlinarith only [hroot.trans hz8]
  have hq1 : q ≤ 1/50 := by linarith only [hq,hp2]
  have hsquare : q^2 ≤ (2*p*z^2)^2 := pow_le_pow_left₀ hq0 hq 2
  have hscale : 4*d*p*z^4 ≤ D := by
    calc
      _ = 4*(p*z^10)*z^14 := by dsimp [d]; ring
      _ = (Real.sqrt s/25)*z^14 := by rw [hpz]; ring
      _ ≤ z*z^14 := mul_le_mul_of_nonneg_right
        (by nlinarith only [hroot,Real.sqrt_nonneg s]) (pow_nonneg hz.le _)
      _ = _ := by dsimp [D]; ring
  have hheavy : d*q^2 ≤ D*p := by
    calc
      _ ≤ d*(2*p*z^2)^2 := mul_le_mul_of_nonneg_left hsquare hd0
      _ = (4*d*p*z^4)*p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale hp.le
  have hdq : d*q ≤ D := by
    calc
      _ ≤ d*(2*p*z^2) := mul_le_mul_of_nonneg_left hq hd0
      _ ≤ 4*d*p*z^4 := by
        have hpow : z^2 ≤ z^4 := pow_le_pow_right₀ hz1 (by decide)
        have h2 : 2*z^2 ≤ 4*z^4 := by nlinarith only [hpow,sq_nonneg z]
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hd0 hp.le)
        nlinarith only [h3]
      _ ≤ _ := hscale
  have hDq : D*q^2 ≤ 1/2500 := by
    apply le_of_mul_le_mul_right _ hz
    calc
      _ ≤ D*(2*p*z^2)^2*z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare hD0.le) hz.le
      _ = 4*(p^2*d) := by dsimp [D,d]; ring
      _ = s/2500 := by rw [hp_sq]; ring
      _ ≤ _ := by nlinarith only [hsz]
  have herr : 2+4*D+6*d*q ≤ 12*D := by linarith
  have hm := mul_le_mul_of_nonneg_left herr (show 0≤2*q^2 by positivity)
  refine ⟨hD0,hp,hp1,hinit,hheavy,?_⟩
  nlinarith only [hm,hq1,hDq]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The maximum-degree version of Theorem 1.2, with absolute constants. -/
theorem independence_max_degree (H : Finset (Finset V)) (hH : IsTripleSystem H)
    (hfree : ¬ HasTightPath H) {d : ℝ} (hdlarge : Real.exp 2000 ≤ d)
    (hd : ∀ v, (degree H v : ℝ) ≤ d) :
    ∃ S : Finset V, Independent H S ∧
      (1/4000:ℝ)*(Fintype.card V : ℝ)*Real.sqrt (Real.log d/d) ≤ S.card := by
  by_cases hV : Nonempty V
  · letI := hV
    have hdpos : 0 < d := (Real.exp_pos _).trans_le hdlarge
    let s := Real.log d/20
    let z := Real.exp s
    let p := samplingProbability s
    have hs : 100 ≤ s := by
      have h := Real.log_le_log (Real.exp_pos 2000) hdlarge
      rw [Real.log_exp] at h
      dsimp [s]
      linarith
    have hs0 : 0 ≤ s := by linarith
    have hz : 0 < z := Real.exp_pos _
    have hdz : z^20=d := by
      dsimp [z,s]
      rw [← Real.exp_nat_mul]
      push_cast
      rw [show (20:ℝ)*(Real.log d/20)=Real.log d by ring,Real.exp_log hdpos]
    have hlog : Real.log d=20*s := by dsimp [s]; ring
    obtain ⟨hD,hp,hp1,hinit,hheavy,hsmall⟩ := scale_estimates s hs
    obtain ⟨S,hI,hS⟩ := independence_from_parameters H hH hfree
      (d:=z^20) (D:=z^15) (p:=p) (s:=s) (fun v => by rw [hdz]; exact hd v)
      hD hp hp1 (by linarith) hinit hheavy hsmall
    have hroot : Real.sqrt (Real.log d/d) ≤ 5*Real.sqrt s/z^10 := by
      rw [hlog,← hdz]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [div_pow,mul_pow,Real.sq_sqrt hs0]
      have hh : (20*s)/z^20 ≤ (25*s)/(z^20) :=
        div_le_div_of_nonneg_right (by linarith) (pow_nonneg hz.le _)
      simpa [show (5:ℝ)^2=25 by norm_num,show (z^10)^2=z^20 by ring] using hh
    have hcomp : (1/4000:ℝ)*(Fintype.card V : ℝ)*Real.sqrt (Real.log d/d) ≤
        (Fintype.card V : ℝ)*p/8 := by
      calc
        _ ≤ (1/4000:ℝ)*(Fintype.card V : ℝ)*(5*Real.sqrt s/z^10) :=
          mul_le_mul_of_nonneg_left hroot (by positivity)
        _ = _ := by dsimp [p,samplingProbability,z]; ring
    exact ⟨S,hI,hcomp.trans hS⟩
  · have hcard : Fintype.card V=0 := Fintype.card_eq_zero_iff.mpr
      (not_nonempty_iff.mp hV)
    refine ⟨∅,?_,?_⟩
    · intro e he hsub
      have heq := Finset.subset_empty.mp hsub
      rw [heq] at he
      have h := hH _ he
      simp at h
    · simp [hcard]

end
end TP3.Sharp

