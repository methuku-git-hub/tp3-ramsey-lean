module

public import TP3.Sharp.Assignment
public import TP3.Sharp.MidpointGain

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : Finset (Finset V)) (owner : Finset V → V)

def processedFactors (u z : ℝ) (hu : 0 ≤ u) (hz : 1 ≤ z) (P : Finset V) : Factors G where
  vertex v := if v ∈ P then u*z^2 else u*z
  edge g := if owner g ∈ P then 0 else 1/4
  vertex_nonneg v := by split <;> positivity
  edge_nonneg g := by split <;> norm_num
  edge_le_one g := by split <;> norm_num

def bareFactors (u z : ℝ) (hu : 0 ≤ u) (hz : 1 ≤ z) (P : Finset V) (x : V) : Factors G where
  vertex v := if v=x then 1 else (processedFactors G owner u z hu hz P).vertex v
  edge g := if owner g=x then 1 else (processedFactors G owner u z hu hz P).edge g
  vertex_nonneg v := by
    split
    · norm_num
    · exact (processedFactors G owner u z hu hz P).vertex_nonneg v
  edge_nonneg g := by
    split
    · norm_num
    · exact (processedFactors G owner u z hu hz P).edge_nonneg g
  edge_le_one g := by
    split
    · norm_num
    · exact (processedFactors G owner u z hu hz P).edge_le_one g

def partition (a : Factors G) : ℝ := ∑ T : Finset V, a.weight T

def absentSum (a : Factors G) (x : V) : ℝ :=
  ∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => x ∉ T), a.weight T

theorem absentSum_nonneg (a : Factors G) (x : V) : 0 ≤ absentSum G a x :=
  Finset.sum_nonneg (fun T _ => a.weight_nonneg T)

theorem avoid_empty_le_absent (a : Factors G) (x : V) (hv : a.vertex x ≤ 1) :
    avoidSum a x ∅ ≤ absentSum G a x := by
  unfold avoidSum absentSum
  apply Finset.sum_le_sum_of_injOn (fun T => T.erase x)
  · intro S hS T hT heq
    change S.erase x = T.erase x at heq
    have hs := (mem_admissible.mp hS).1
    have ht := (mem_admissible.mp hT).1
    calc
      S = insert x (S.erase x) := (Finset.insert_erase hs).symm
      _ = insert x (T.erase x) := by rw [heq]
      _ = T := Finset.insert_erase ht
  · intro T ht
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp ht
    simp
  · intro T ht
    simpa using a.weight_erase_bound T (mem_admissible.mp ht).1 zero_le_one hv
  · exact fun T _ _ => a.weight_nonneg T

omit [Fintype V] in
/-- A multiplier for one vertex and for all its assigned triples. -/
theorem weight_factorization (a b : Factors G) (x : V) (r s : ℝ)
    (hv : ∀ v, b.vertex v = a.vertex v * (if v=x then r else 1))
    (he : ∀ g, b.edge g = a.edge g * (if owner g=x then s else 1))
    (T : Finset V) :
    b.weight T = a.weight T * (if x∈T then r else 1) *
      ∏ g ∈ induced G T, if owner g=x then s else 1 := by
  unfold Factors.weight
  simp_rw [hv,he,Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq']
  ring

omit [Fintype V] in
theorem before_vertex_eq (u z : ℝ) (hu : 0 ≤ u) (hz : 1 ≤ z) (P : Finset V)
    (x : V) (hx : x ∉ P) (v : V) :
    (processedFactors G owner u z hu hz P).vertex v =
      (bareFactors G owner u z hu hz P x).vertex v * (if v=x then u*z else 1) := by
  by_cases h : v=x
  · subst v; simp [processedFactors,bareFactors,hx]
  · simp [processedFactors,bareFactors,h]

omit [Fintype V] in
theorem before_edge_eq (u z : ℝ) (hu : 0 ≤ u) (hz : 1 ≤ z) (P : Finset V)
    (x : V) (hx : x ∉ P) (g : Finset V) :
    (processedFactors G owner u z hu hz P).edge g =
      (bareFactors G owner u z hu hz P x).edge g * (if owner g=x then 1/4 else 1) := by
  by_cases h : owner g=x
  · simp [processedFactors,bareFactors,h,hx]
  · simp [processedFactors,bareFactors,h]

omit [Fintype V] in
theorem after_vertex_eq (u z : ℝ) (hu : 0 ≤ u) (hz : 1 ≤ z) (P : Finset V)
    (x : V) (v : V) :
    (processedFactors G owner u z hu hz (insert x P)).vertex v =
      (bareFactors G owner u z hu hz P x).vertex v * (if v=x then u*z^2 else 1) := by
  by_cases h : v=x <;> simp [processedFactors,bareFactors,h]

omit [Fintype V] in
theorem after_edge_eq (u z : ℝ) (hu : 0 ≤ u) (hz : 1 ≤ z) (P : Finset V)
    (x : V) (g : Finset V) :
    (processedFactors G owner u z hu hz (insert x P)).edge g =
      (bareFactors G owner u z hu hz P x).edge g * (if owner g=x then 0 else 1) := by
  by_cases h : owner g=x <;> simp [processedFactors,bareFactors,h]

/-- In a set containing x, assigned pairs correspond exactly to the
induced triples owned by x. -/
theorem assigned_count (hG : IsTripleSystem G) (hown : ∀ g ∈ G, owner g ∈ g)
    (x : V) {T : Finset V} (hx : x ∈ T) :
    ((assigned G owner x).filter (fun e => e ⊆ T)).card =
      ((induced G T).filter (fun g => owner g=x)).card := by
  refine Finset.card_bij' (fun e _ => insert x e) (fun g _ => g.erase x) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨hm,heT⟩ := Finset.mem_filter.mp he
    obtain ⟨_,_,hg,ho⟩ := mem_assigned.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hg,Finset.insert_subset hx heT⟩,ho⟩
  · intro g hg
    obtain ⟨hi,ho⟩ := Finset.mem_filter.mp hg
    obtain ⟨hgG,hgT⟩ := Finset.mem_filter.mp hi
    have hxg : x ∈ g := ho ▸ hown g hgG
    have hc : (g.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxg,hG g hgG]
    exact Finset.mem_filter.mpr ⟨mem_assigned.mpr
      ⟨hc,Finset.notMem_erase _ _,by simpa [Finset.insert_erase hxg] using hgG,
        by simpa [Finset.insert_erase hxg] using ho⟩,(Finset.erase_subset _ _).trans hgT⟩
  · intro e he
    have h := (mem_assigned.mp (Finset.mem_filter.mp he).1).2.1
    exact Finset.erase_insert h
  · intro g hg
    obtain ⟨hi,ho⟩ := Finset.mem_filter.mp hg
    have hxg : x ∈ g := ho ▸ hown g (Finset.mem_filter.mp hi).1
    exact Finset.insert_erase hxg

theorem assigned_product (hG : IsTripleSystem G) (hown : ∀ g ∈ G, owner g ∈ g)
    (x : V) {T : Finset V} (hx : x ∈ T) (s : ℝ) :
    (∏ g ∈ induced G T, if owner g=x then s else 1) =
      ∏ f ∈ assigned G owner x, if f ⊆ T then s else 1 := by
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  simp only [Finset.prod_const]
  rw [assigned_count G owner hG hown x hx]

omit [Fintype V] in
theorem unassigned_product (hown : ∀ g ∈ G, owner g ∈ g)
    (x : V) {T : Finset V} (hx : x ∉ T) (s : ℝ) :
    (∏ g ∈ induced G T, if owner g=x then s else 1) = 1 := by
  apply Finset.prod_eq_one
  intro g hg
  obtain ⟨hgG,hgT⟩ := Finset.mem_filter.mp hg
  have hn : owner g ≠ x := fun h => hx (hgT (h ▸ hown g hgG))
  simp [hn]

omit [Fintype V] in
theorem forbidden_product (M : Finset (Finset V)) (T : Finset V) :
    (∏ f ∈ M, if f ⊆ T then (0:ℝ) else 1) =
      if Independent M T then 1 else 0 := by
  by_cases h : Independent M T
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one (fun f hf => by simp [h f hf])
  · rw [ite_eq_right h]
    simp only [Independent] at h
    push Not at h
    obtain ⟨f,hf,hsub⟩ := h
    exact Finset.prod_eq_zero hf (by simp [hsub])

/-- The partition before and after a vertex step. -/
theorem vertex_partitions (hG : IsTripleSystem G) (hown : ∀ g ∈ G, owner g ∈ g)
    (u z : ℝ) (hu : 0 ≤ u) (hz : 1 ≤ z) (P : Finset V) (x : V) (hx : x ∉ P) :
    let a := bareFactors G owner u z hu hz P x
    partition G (processedFactors G owner u z hu hz P) =
      absentSum G a x + (u*z)*softSum a x (assigned G owner x) ∧
    partition G (processedFactors G owner u z hu hz (insert x P)) =
      absentSum G a x + (u*z^2)*avoidSum a x (assigned G owner x) := by
  let a := bareFactors G owner u z hu hz P x
  let M := assigned G owner x
  let before := processedFactors G owner u z hu hz P
  let after := processedFactors G owner u z hu hz (insert x P)
  let B := (Finset.univ : Finset (Finset V)).filter (fun T => x ∉ T)
  let C := admissible x ∅
  have hc : C = Finset.univ.filter (fun T => x ∈ T) := by
    ext T
    simp [C,Independent]
  have hsplit (b : Factors G) : partition G b =
      (∑ T ∈ B, b.weight T) + ∑ T ∈ C, b.weight T := by
    unfold partition
    rw [hc]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset V => x ∈ T)
      b.weight).symm.trans (add_comm _ _)
  have hbefore (T : Finset V) : before.weight T =
      a.weight T * (if x∈T then u*z else 1) *
        ∏ g ∈ induced G T, if owner g=x then (1/4:ℝ) else 1 :=
    weight_factorization G owner a before x _ _
      (before_vertex_eq G owner u z hu hz P x hx) (before_edge_eq G owner u z hu hz P x hx) T
  have hafter (T : Finset V) : after.weight T =
      a.weight T * (if x∈T then u*z^2 else 1) *
        ∏ g ∈ induced G T, if owner g=x then (0:ℝ) else 1 :=
    weight_factorization G owner a after x _ _
      (after_vertex_eq G owner u z hu hz P x) (after_edge_eq G owner u z hu hz P x) T
  have hb0 : ∑ T ∈ B, before.weight T = absentSum G a x := by
    apply Finset.sum_congr rfl
    intro T ht
    have hn := (Finset.mem_filter.mp ht).2
    rw [hbefore,ite_eq_right hn,unassigned_product G owner hown x hn]
    ring
  have hb1 : ∑ T ∈ C, before.weight T = (u*z)*softSum a x M := by
    unfold softSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T ht
    have hT := (mem_admissible.mp ht).1
    rw [hbefore,ite_eq_left hT,assigned_product G owner hG hown x hT]
    unfold penalty
    ring
  have ha0 : ∑ T ∈ B, after.weight T = absentSum G a x := by
    apply Finset.sum_congr rfl
    intro T ht
    have hn := (Finset.mem_filter.mp ht).2
    rw [hafter,ite_eq_right hn,unassigned_product G owner hown x hn]
    ring
  have ha1 : ∑ T ∈ C, after.weight T = (u*z^2)*avoidSum a x M := by
    unfold avoidSum
    rw [Finset.mul_sum]
    have hf : admissible x M = C.filter (fun T => Independent M T) := by
      ext T
      constructor
      · intro ht
        obtain ⟨hxT,hI⟩ := mem_admissible.mp ht
        exact Finset.mem_filter.mpr ⟨mem_admissible.mpr ⟨hxT,by simp [Independent]⟩,hI⟩
      · intro ht
        obtain ⟨htC,hI⟩ := Finset.mem_filter.mp ht
        exact mem_admissible.mpr ⟨(mem_admissible.mp htC).1,hI⟩
    rw [hf,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T ht
    have hT := (mem_admissible.mp ht).1
    rw [hafter,ite_eq_left hT,assigned_product G owner hG hown x hT,forbidden_product]
    split <;> ring
  exact ⟨by rw [hsplit,hb0,hb1],by rw [hsplit,ha0,ha1]⟩

theorem vertex_step_algebra {B A₀ A₁ Ahalf u z : ℝ}
    (hB : 0 ≤ B) (h0 : 0 ≤ A₀) (_hh : 0 ≤ Ahalf) (hu : 0 ≤ u) (hz : 1 ≤ z)
    (hmid : Ahalf^2 ≤ A₀*A₁) (hBA : A₁ ≤ B) :
    B+u*z*Ahalf ≤ (1+u)*(B+u*z^2*A₀) := by
  have hafter : 0 ≤ B+u*z^2*A₀ := by positivity
  by_cases h : Ahalf ≤ z*A₀
  · have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ u*z by positivity)
    have hu' := mul_nonneg hu hafter
    nlinarith only [h',hu']
  · have hs : z*A₀ < Ahalf := lt_of_not_ge h
    have hhp : 0 < Ahalf := lt_of_le_of_lt (by positivity) hs
    have hb : z*Ahalf ≤ B := by
      by_contra! hn
      have h1 := mul_lt_mul_of_pos_right hs hhp
      have h2 := mul_le_mul_of_nonneg_left (hBA.trans hn.le) h0
      nlinarith only [h1,h2,hmid]
    have h1 := mul_le_mul_of_nonneg_left hb hu
    have h2 : 0 ≤ (1+u)*(u*z^2*A₀) := by positivity
    nlinarith only [h1,h2]

/-- A whole vertex step costs at most the factor 1+u, where u is the
Bernoulli odds p/(1-p). The comparison is independent of the order of
the processed vertices. -/
theorem vertex_step (hG : IsTripleSystem G) (hown : ∀ g ∈ G, owner g ∈ g)
    (u z : ℝ) (hu : 0 ≤ u) (hz : 1 ≤ z) (P : Finset V) (x : V) (hx : x ∉ P)
    {d D K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ v, (degree (assigned G owner x) v : ℝ) ≤ K)
    (hD : ∀ f : Finset V, f.card=2 → ((completions G f).card : ℝ) ≤ D)
    (hd : ∀ v, (degree G v : ℝ) ≤ d)
    (hsmall : 8*K*(u*z^2)+(u*z^2)^2*K*(2+4*D+6*d*(u*z^2)) ≤ 1) :
    partition G (processedFactors G owner u z hu hz P) ≤
      (1+u)*partition G (processedFactors G owner u z hu hz (insert x P)) := by
  obtain ⟨hbefore,hafter⟩ := vertex_partitions G owner hG hown u z hu hz P x hx
  let a := bareFactors G owner u z hu hz P x
  let M := assigned G owner x
  change partition G (processedFactors G owner u z hu hz P) =
    absentSum G a x + (u*z)*softSum a x M at hbefore
  change partition G (processedFactors G owner u z hu hz (insert x P)) =
    absentSum G a x + (u*z^2)*avoidSum a x M at hafter
  rw [hbefore,hafter]
  have hv (v : V) (hv : v ≠ x) : a.vertex v ≤ u*z^2 := by
    dsimp [a,bareFactors]
    rw [ite_eq_right hv]
    dsimp [processedFactors]
    split
    · exact le_rfl
    · apply mul_le_mul_of_nonneg_left _ hu
      nlinarith [sq_nonneg (z-1)]
  have hm := midpoint a x M (assigned_pairs G owner x)
    (fun f hf => (mem_assigned.mp hf).2.1) hG hK0
    (by positivity : 0≤u*z^2) hv hK hD hd hsmall
  have hB := avoid_empty_le_absent G a x (by simp [a,bareFactors])
  exact vertex_step_algebra (absentSum_nonneg G a x) (avoidSum_nonneg a x M)
    (softSum_nonneg a x M) hu hz hm hB

theorem process_all (hG : IsTripleSystem G) (hown : ∀ g ∈ G, owner g ∈ g)
    (u z : ℝ) (hu : 0 ≤ u) (hz : 1 ≤ z) (P : Finset V)
    {d D K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x v, (degree (assigned G owner x) v : ℝ) ≤ K)
    (hD : ∀ f : Finset V, f.card=2 → ((completions G f).card : ℝ) ≤ D)
    (hd : ∀ v, (degree G v : ℝ) ≤ d)
    (hsmall : 8*K*(u*z^2)+(u*z^2)^2*K*(2+4*D+6*d*(u*z^2)) ≤ 1) :
    partition G (processedFactors G owner u z hu hz ∅) ≤
      (1+u)^P.card * partition G (processedFactors G owner u z hu hz P) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have hstep := vertex_step G owner hG hown u z hu hz P x hx hK0
      (hK x) hD hd hsmall
    calc
      _ ≤ (1+u)^P.card * partition G (processedFactors G owner u z hu hz P) := ih
      _ ≤ (1+u)^P.card * ((1+u)*partition G (processedFactors G owner u z hu hz (insert x P))) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = _ := by rw [Finset.card_insert_of_notMem hx,pow_succ]; ring

end
end TP3.Sharp

