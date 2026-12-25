module

public import TP3.Sharp.LowerExistence
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace TP3.Sharp

noncomputable section

theorem choose_three_lower (t : ℕ) (ht : 4 ≤ t) :
    (t:ℝ)^3/24 ≤ (t.choose 3 : ℝ) := by
  have he := Nat.descFactorial_eq_factorial_mul_choose t 3
  rw [show t.descFactorial 3 = (t-2)*((t-1)*t) by
    rw [show 3=2+1 by decide,Nat.descFactorial_succ,
      show 2=1+1 by decide,Nat.descFactorial_succ,
      show 1=0+1 by decide,Nat.descFactorial_succ]
    simp] at he
  norm_num at he
  have he' : ((t-2:ℕ):ℝ)*(((t-1:ℕ):ℝ)*(t:ℝ)) = 6*(t.choose 3:ℝ) := by
    exact_mod_cast he
  rw [Nat.cast_sub (by omega : 2≤t),Nat.cast_sub (by omega : 1≤t)] at he'
  push_cast at he'
  have ht4 : (4:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (t:ℝ)/2 ≤ t-1 := by linarith
  have h2 : (t:ℝ)/2 ≤ t-2 := by linarith
  have h3 : (t:ℝ)/2*((t:ℝ)/2) ≤ ((t:ℝ)-2)*((t:ℝ)-1) :=
    mul_le_mul h2 h1 (by positivity) (by linarith)
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0≤(t:ℝ) by positivity)
  nlinarith only [he',h4]

/-- The union bound is less than one with the stated floor choice. -/
theorem lower_parameters (t : ℕ) (ht : 20000 ≤ t)
    (hlogt : 1 ≤ Real.log (t:ℝ)) :
    ∃ n : ℕ, 0<n ∧ (1/20000:ℝ)*(t:ℝ)^2/Real.log (t:ℝ) ≤ n ∧
      ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ (3*(n:ℝ))*lam ≤ 1/2 ∧
        ((n:ℝ)^t)*(1-lam/2)^(t.choose 3)<1 := by
  let T : ℝ := t
  let L := Real.log T
  have ht0 : 0 < T := by
    change 0 < (t:ℝ)
    exact_mod_cast (by omega : 0<t)
  have ht' : (20000:ℝ) ≤ T := by
    change (20000:ℝ) ≤ (t:ℝ)
    exact_mod_cast ht
  have hL1 : 1 ≤ L := hlogt
  have hL : 0 < L := by linarith
  have hLt : L ≤ T := Real.log_le_self ht0.le
  let X := T^2/(10000*L)
  have hX0 : 0 ≤ X := by positivity
  have hX : T/10000 ≤ X := by
    dsimp [X]
    apply (le_div_iff₀ (by positivity : 0<10000*L)).mpr
    have hh := mul_le_mul_of_nonneg_left hLt ht0.le
    nlinarith only [hh]
  have hX2 : 2 ≤ X := by linarith only [ht',hX]
  let n : ℕ := ⌊X⌋₊
  have hnlo : X/2 ≤ (n:ℝ) := by
    have hh := Nat.lt_floor_add_one X
    change X < (n:ℝ)+1 at hh
    linarith only [hh,hX2]
  have hnhi : (n:ℝ) ≤ X := Nat.floor_le hX0
  have hn1 : (1:ℝ) ≤ n := by linarith only [hnlo,hX2]
  have hn0 : 0 < (n:ℝ) := by linarith
  have hnNat : 0<n := by exact_mod_cast hn0
  have hnsharp : (1/20000:ℝ)*T^2/L ≤ (n:ℝ) := by
    calc
      _ = X/2 := by dsimp [X]; ring
      _ ≤ _ := hnlo
  let lam := 1/(6*(n:ℝ))
  have hlam : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := by
    dsimp [lam]
    apply (div_le_iff₀ (by positivity : 0<6*(n:ℝ))).mpr
    linarith
  have hlamC : (3*(n:ℝ))*lam ≤ 1/2 := by
    dsimp [lam]
    field_simp
    linarith
  have hnT : (n:ℝ) ≤ T^2 := by
    apply hnhi.trans
    dsimp [X]
    apply (div_le_iff₀ (by positivity : 0<10000*L)).mpr
    nlinarith only [mul_nonneg (sq_nonneg T) (show 0≤L-1 by linarith)]
  have hlogn : Real.log (n:ℝ) ≤ 2*L := by
    have h := Real.log_le_log hn0 hnT
    rw [Real.log_pow] at h
    simpa [L] using h
  have hk : T^3/24 ≤ (t.choose 3:ℝ) := choose_three_lower t (by omega)
  have hnum : (n:ℝ)*(10000*L) ≤ T^2 :=
    (le_div_iff₀ (by positivity : 0<10000*L)).mp hnhi
  have hmul : 3*T*L ≤ (t.choose 3:ℝ)/(12*(n:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0<12*(n:ℝ))).mpr
    have h := mul_le_mul_of_nonneg_left hnum ht0.le
    have ht3 : 0 ≤ T^3 := by positivity
    nlinarith only [h,hk,ht3]
  have hpow : (1-lam/2)^(t.choose 3) ≤ Real.exp (-(t.choose 3:ℝ)*lam/2) := by
    have hbase : 1-lam/2 ≤ Real.exp (-lam/2) := by
      have hh := Real.add_one_le_exp (-lam/2)
      linarith only [hh]
    have h := pow_le_pow_left₀ (show 0≤1-lam/2 by linarith) hbase (t.choose 3)
    rw [← Real.exp_nat_mul] at h
    convert h using 2
    ring
  have hpowN : (n:ℝ)^t = Real.exp (T*Real.log (n:ℝ)) := by
    rw [show T=(t:ℝ) from rfl,Real.exp_nat_mul,Real.exp_log hn0]
  refine ⟨n,hnNat,hnsharp,lam,hlam,hlam1,hlamC,?_⟩
  calc
    _ ≤ Real.exp (T*Real.log (n:ℝ))*Real.exp (-(t.choose 3:ℝ)*lam/2) := by
      rw [← hpowN]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = Real.exp (T*Real.log (n:ℝ)-(t.choose 3:ℝ)/(12*(n:ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [lam]
      field_simp
      ring
    _ < Real.exp 0 := by
      apply Real.exp_lt_exp.mpr
      have h := mul_le_mul_of_nonneg_left hlogn ht0.le
      have hpos := mul_pos ht0 hL
      nlinarith only [h,hmul,hpos]
    _ = 1 := Real.exp_zero

/-- The unconditional lower Ramsey bound, given by a linear system. -/
theorem lower_witness :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, 3 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t →
        ∃ N : ℕ, c*(t:ℝ)^2/Real.log (t:ℝ) ≤ N ∧
          ∃ H : Finset (Finset (Fin N)), IsTripleSystem H ∧ ¬ HasTightPath H ∧
            ∀ S : Finset (Fin N), S.card=t → ¬ Independent H S := by
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.exp 1)
  refine ⟨1/20000,by norm_num,max 20000 M,by omega,?_⟩
  intro t ht
  have ht20 : 20000≤t := by omega
  have hMt : (M:ℝ) ≤ t := by exact_mod_cast (by omega : M≤t)
  have hlog : 1 ≤ Real.log (t:ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) (hM.le.trans hMt)
    simpa only [Real.log_exp] using h
  obtain ⟨N,_,hN,lam,h0,h1,h2,h3⟩ := lower_parameters t ht20 hlog
  obtain ⟨H,hH,hlin,hS⟩ := linear_exists (V:=Fin N) t h0 h1
    (by simpa only [Fintype.card_fin] using h2)
    (by simpa only [Fintype.card_fin] using h3)
  exact ⟨N,hN,H,hH,linear_pathFree hlin,hS⟩

end
end TP3.Sharp

