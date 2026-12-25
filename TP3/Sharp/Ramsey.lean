module

public import TP3.Sharp.Independence
public import TP3.Sharp.LowerScale
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace TP3

noncomputable section

/-- The finite red-blue Ramsey property. H is the red family. -/
def RamseyAt (n t : ℕ) : Prop :=
  ∀ H : Finset (Finset (Fin n)), IsTripleSystem H →
    HasTightPath H ∨ ∃ S : Finset (Fin n), S.card = t ∧ Independent H S

/-- The least n with the tight-path-versus-clique Ramsey property. -/
def tightRamsey (t : ℕ) : ℕ := sInf {n : ℕ | RamseyAt n t}

/-- The upper bound in Theorem 1.1. This is deduced from the
average-degree theorem, using the degree bound for path-free systems. -/
theorem ramsey_upper_bound_sharp :
    ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℕ, 3 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t →
        ∃ N : ℕ, (N : ℝ) ≤ C * (t : ℝ) ^ 2 / Real.log (t : ℝ) ∧ RamseyAt N t := by
  obtain ⟨c,hc,n₀,hi⟩ := Sharp.independence_n
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp 1)
  let A : ℝ := max 1 (1 / c ^ 2)
  have hA : 1 ≤ A := le_max_left _ _
  have hAc : 1 ≤ c ^ 2 * A := by
    have hpos : 0 < c ^ 2 := sq_pos_of_pos hc
    have hh : 1 / c ^ 2 ≤ A := le_max_right _ _
    have := (div_le_iff₀ hpos).mp hh
    nlinarith
  refine ⟨A+1, by linarith, max n₀ (max 3 m), ?_, ?_⟩
  · omega
  intro t ht
  have htm : m ≤ t := by omega
  have htn : n₀ ≤ t := by omega
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hexpt : Real.exp 1 < (t : ℝ) := hm.trans_le (by exact_mod_cast htm)
  have hlogt : 1 < Real.log (t : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 1) hexpt
    simpa using this
  let L : ℝ := Real.log (t : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hLt : L ≤ (t : ℝ) := Real.log_le_self htpos.le
  have htbase : (t : ℝ) ≤ (t : ℝ)^2 / L := by
    apply (le_div_iff₀ hL).mpr
    nlinarith [mul_le_mul_of_nonneg_left hLt htpos.le]
  let N : ℕ := ⌈A * (t : ℝ)^2 / L⌉₊
  have hNlow : A * (t : ℝ)^2 / L ≤ (N : ℝ) := Nat.le_ceil _
  have hbase : (t : ℝ)^2 / L ≤ A * (t : ℝ)^2 / L := by
    have hp : 0 ≤ (t : ℝ)^2 / L := by positivity
    calc
      (t : ℝ)^2 / L ≤ A * ((t : ℝ)^2 / L) := by nlinarith
      _ = _ := by ring
  have htN : (t : ℝ) ≤ N := htbase.trans (hbase.trans hNlow)
  have htNnat : t ≤ N := by exact_mod_cast htN
  have hNpos : 0 < (N : ℝ) := htpos.trans_le htN
  have hNupper : (N : ℝ) ≤ (A+1) * (t : ℝ)^2 / L := by
    have hbpos : 0 ≤ A * (t : ℝ)^2 / L := by positivity
    have hh : (N : ℝ) < A * (t : ℝ)^2 / L + 1 := Nat.ceil_lt_add_one hbpos
    have hbone : 1 ≤ (t : ℝ)^2 / L := ht1.trans htbase
    calc
      (N : ℝ) ≤ A * (t : ℝ)^2 / L + 1 := hh.le
      _ ≤ A * (t : ℝ)^2 / L + (t : ℝ)^2 / L := by linarith
      _ = _ := by ring
  refine ⟨N, hNupper, ?_⟩
  intro H hH
  by_cases hp : HasTightPath H
  · exact Or.inl hp
  right
  obtain ⟨S,hS,hcard⟩ := hi N (htn.trans htNnat) H hH hp
  have hlogN : Real.log (t : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log htpos htN
  have hLN : L ≤ Real.log (N : ℝ) := hlogN
  have hNL : A * (t : ℝ)^2 ≤ (N : ℝ) * L :=
    (div_le_iff₀ hL).mp hNlow
  have hquad : (t : ℝ)^2 ≤ c^2 * ((N : ℝ) * Real.log (N : ℝ)) := by
    calc
      (t : ℝ)^2 ≤ (c^2 * A) * (t : ℝ)^2 := by
        nlinarith [sq_nonneg (t : ℝ)]
      _ = c^2 * (A * (t : ℝ)^2) := by ring
      _ ≤ c^2 * ((N : ℝ) * L) := mul_le_mul_of_nonneg_left hNL (sq_nonneg c)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hLN hNpos.le) (sq_nonneg c)
  have hroot : (t : ℝ) ≤ c * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
    have hh := Real.sqrt_le_sqrt hquad
    simpa [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
      abs_of_pos hc, abs_of_nonneg htpos.le] using hh
  have htc : t ≤ S.card := by exact_mod_cast (hroot.trans hcard)
  obtain ⟨T,hTS,hTcard⟩ := Finset.exists_subset_card_eq htc
  exact ⟨T,hTcard,independent_mono hS hTS⟩

/-- The lower bound in Theorem 1.1. -/
theorem ramsey_lower_bound_sharp :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, 3 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t →
        ∃ N : ℕ, c*(t:ℝ)^2/Real.log (t:ℝ) ≤ N ∧ ¬ RamseyAt N t := by
  obtain ⟨c,hc,t₀,ht₀,h⟩ := Sharp.lower_witness
  refine ⟨c,hc,t₀,ht₀,?_⟩
  intro t ht
  obtain ⟨N,hN,H,hH,hfree,hI⟩ := h t ht
  refine ⟨N,hN,?_⟩
  intro hR
  rcases hR H hH with hpath|⟨S,hs,hS⟩
  · exact hfree hpath
  · exact hI S hs hS


/-- The Ramsey property is monotone in the number of vertices. -/
theorem ramseyAt_mono {n m t : ℕ} (hnm : n ≤ m) (hR : RamseyAt n t) :
    RamseyAt m t := by
  classical
  intro H hH
  let f : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let G : Finset (Finset (Fin n)) := Finset.univ.filter (fun e => e.image f ∈ H)
  have hmem (e : Finset (Fin n)) : e ∈ G ↔ e.image f ∈ H := by
    simp [G]
  have hG : IsTripleSystem G := by
    intro e he
    have h := hH _ ((hmem e).mp he)
    simpa only [Finset.card_image_of_injective _ f.injective] using h
  rcases hR G hG with hP|⟨S,hcard,hI⟩
  · left
    obtain ⟨a,b,c,d,e,hdis,h₁,h₂,h₃⟩ := hP
    have hmap : ([a,b,c,d,e].map f).Pairwise (· ≠ ·) := by
      rw [List.pairwise_map]
      exact hdis.imp (fun hne hEq => hne (f.injective hEq))
    refine ⟨f a,f b,f c,f d,f e,by simpa using hmap,?_,?_,?_⟩
    · simpa using (hmem _).mp h₁
    · simpa using (hmem _).mp h₂
    · simpa using (hmem _).mp h₃
  · right
    refine ⟨S.image f,by simpa only [Finset.card_image_of_injective _ f.injective] using hcard,?_⟩
    intro e he hes
    let U := S.filter (fun v => f v ∈ e)
    have hU : U.image f = e := by
      ext v
      constructor
      · intro hv
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hw).2
      · intro hv
        obtain ⟨w,hw,hEq⟩ := Finset.mem_image.mp (hes hv)
        exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,hEq.symm ▸ hv⟩,hEq⟩
    have hUG : U ∈ G := (hmem U).mpr (hU.symm ▸ he)
    exact hI U hUG (Finset.filter_subset _ _)

/-- Theorem 1.1, the order of magnitude of the actual least Ramsey number. -/
theorem ramsey_sharp_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ t₀ : ℕ, 3 ≤ t₀ ∧
      ∀ t : ℕ, t₀ ≤ t →
        c*(t:ℝ)^2/Real.log (t:ℝ) ≤ (tightRamsey t:ℝ) ∧
        (tightRamsey t:ℝ) ≤ C*(t:ℝ)^2/Real.log (t:ℝ) := by
  obtain ⟨C,hC,u,hu,hU⟩ := ramsey_upper_bound_sharp
  obtain ⟨c,hc,l,hl,hL⟩ := ramsey_lower_bound_sharp
  refine ⟨c,C,hc,hC,max u l,by omega,?_⟩
  intro t ht
  obtain ⟨N,hN,hRN⟩ := hU t (by omega)
  obtain ⟨M,hM,hRM⟩ := hL t (by omega)
  have hex : {n : ℕ | RamseyAt n t}.Nonempty := ⟨N,hRN⟩
  have hleast : RamseyAt (tightRamsey t) t := Nat.sInf_mem hex
  have hupper : tightRamsey t ≤ N :=
    Nat.sInf_le (show N ∈ {n : ℕ | RamseyAt n t} from hRN)
  have hlower : M < tightRamsey t :=
    lt_of_not_ge (fun h => hRM (ramseyAt_mono h hleast))
  exact ⟨hM.trans (by exact_mod_cast hlower.le), (by exact_mod_cast hupper : 
    (tightRamsey t:ℝ)≤N).trans hN⟩

end
end TP3
