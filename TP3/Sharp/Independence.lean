module

public import TP3.Sharp.AverageDegree

@[expose] public section

namespace TP3

noncomputable section
open scoped BigOperators

/-- Theorem 1.2 of the manuscript. The average degree is stated without
division so that the empty vertex set is covered as well. -/
theorem independence_bound_sharp :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℝ, 1 < d₀ ∧
      ∀ (n : ℕ) (d : ℝ), d₀ ≤ d →
        ∀ H : Finset (Finset (Fin n)), IsTripleSystem H → ¬ HasTightPath H →
          3*(H.card:ℝ) ≤ (n:ℝ)*d →
          ∃ S : Finset (Fin n), Independent H S ∧
            c*(n:ℝ)*Real.sqrt (Real.log d/d) ≤ S.card := by
  refine ⟨1/16000,by norm_num,Real.exp 2000,Real.one_lt_exp_iff.mpr (by norm_num),?_⟩
  intro n d hd H hH hfree hdeg
  have hd' : 3*(H.card:ℝ) ≤ (Fintype.card (Fin n):ℝ)*d := by
    simpa only [Fintype.card_fin] using hdeg
  simpa only [Fintype.card_fin] using Sharp.independence_average H hH hfree hd hd'

namespace Sharp

/-- The independence estimate specialized to n vertices. -/
theorem independence_n : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
    ∀ n : ℕ, n₀ ≤ n →
      ∀ H : Finset (Finset (Fin n)), IsTripleSystem H → ¬ HasTightPath H →
      ∃ S : Finset (Fin n), Independent H S ∧
        c*Real.sqrt ((n:ℝ)*Real.log (n:ℝ)) ≤ S.card := by
  obtain ⟨c,hc,d₀,hd₀,hi⟩ := TP3.independence_bound_sharp
  obtain ⟨N,hN⟩ := exists_nat_gt d₀
  refine ⟨c/2,by positivity,max 1 N,?_⟩
  intro n hn H hH hfree
  have hnN : N≤n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1≤n)
  have hd : d₀ ≤ 3*(n:ℝ) := by
    have h := hN.le.trans (show (N:ℝ)≤n by exact_mod_cast hnN)
    linarith
  have hdeg : ∀ v : Fin n, (degree H v:ℝ) ≤ 3*(n:ℝ) := by
    intro v
    simpa only [Fintype.card_fin] using pathFree_degree_bound hH hfree v
  have havg : 3*(H.card:ℝ) ≤ (Fintype.card (Fin n):ℝ)*(3*(n:ℝ)) := by
    have h := Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin n)))
      (f:=fun v => (degree H v:ℝ)) (g:=fun _ => 3*(n:ℝ)) (fun v _ => hdeg v)
    have hsum : ∑ v : Fin n, (degree H v:ℝ) = 3*(H.card:ℝ) := by
      exact_mod_cast sum_degree_triples hH
    rw [hsum] at h
    simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] using h
  obtain ⟨S,hS,hsize⟩ := hi n (3*(n:ℝ)) hd H hH hfree
    (by simpa only [Fintype.card_fin] using havg)
  have hl := Real.log_le_log hn0 (show (n:ℝ)≤3*(n:ℝ) by linarith)
  have hlog0 := Real.log_nonneg hn1
  have hlog3 : 0 ≤ Real.log (3*(n:ℝ)) := hlog0.trans hl
  have hroot : (1/2:ℝ)*Real.sqrt ((n:ℝ)*Real.log (n:ℝ)) ≤
      (n:ℝ)*Real.sqrt (Real.log (3*(n:ℝ))/(3*(n:ℝ))) := by
    have hbase : 0 ≤ (n:ℝ)*Real.log (n:ℝ) := mul_nonneg hn0.le hlog0
    have hnorm : (n:ℝ)*Real.sqrt (Real.log (3*(n:ℝ))/(3*(n:ℝ))) =
        Real.sqrt ((n:ℝ)*Real.log (3*(n:ℝ))/3) := by
      calc
        _ = Real.sqrt ((n:ℝ)^2)*Real.sqrt (Real.log (3*(n:ℝ))/(3*(n:ℝ))) := by
          rw [Real.sqrt_sq hn0.le]
        _ = Real.sqrt ((n:ℝ)^2*(Real.log (3*(n:ℝ))/(3*(n:ℝ)))) :=
          (Real.sqrt_mul (sq_nonneg (n:ℝ)) _).symm
        _ = _ := by congr 1; field_simp
    rw [hnorm]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt hbase]
    have h := mul_le_mul_of_nonneg_left hl hn0.le
    norm_num
    nlinarith only [h,mul_nonneg hn0.le hlog0]
  refine ⟨S,hS,?_⟩
  calc
    _ = c*((1/2:ℝ)*Real.sqrt ((n:ℝ)*Real.log (n:ℝ))) := by ring
    _ ≤ c*((n:ℝ)*Real.sqrt (Real.log (3*(n:ℝ))/(3*(n:ℝ)))) :=
      mul_le_mul_of_nonneg_left hroot hc.le
    _ ≤ _ := by simpa only [mul_assoc] using hsize


end Sharp
end
end TP3
