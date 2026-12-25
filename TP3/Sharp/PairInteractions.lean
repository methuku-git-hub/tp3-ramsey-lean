module

public import TP3.CorePairs

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pairs in F incident with at least one vertex of A. -/
def incident (F : Finset (Finset V)) (A : Finset V) : Finset (Finset V) :=
  A.biUnion (fun v => F.filter (fun f => v ∈ f))

omit [Fintype V] in
theorem incident_card (F : Finset (Finset V)) (A : Finset V) {K : ℝ}
    (hK : ∀ v, (degree F v : ℝ) ≤ K) :
    ((incident F A).card : ℝ) ≤ (A.card : ℝ)*K := by
  calc
    _ ≤ ∑ v ∈ A, ((F.filter (fun f => v ∈ f)).card : ℝ) := by
      unfold incident
      exact_mod_cast (Finset.card_biUnion_le (s:=A) (t:=fun v => F.filter (fun f => v ∈ f)))
    _ ≤ ∑ _v ∈ A, K := Finset.sum_le_sum (fun v _ => hK v)
    _ = _ := by simp

omit [Fintype V] in
/-- A triple supported on the union of two disjoint pairs contains a whole
pair. This gives an orientation with bounded outdegree for the graph of
their interactions. -/
theorem triple_contains_pair {e f g : Finset V} (he : e.card=2) (hf : f.card=2)
    (hg : g.card=3) (hsub : g ⊆ e ∪ f) : e ⊆ g ∨ f ⊆ g := by
  by_contra! h
  have h1 : (g ∩ e).card < 2 := by
    rw [← he]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,?_⟩
    intro hh
    exact h.1 (hh ▸ Finset.inter_subset_left)
  have h2 : (g ∩ f).card < 2 := by
    rw [← hf]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,?_⟩
    intro hh
    exact h.2 (hh ▸ Finset.inter_subset_left)
  have h3 : g ⊆ (g ∩ e) ∪ (g ∩ f) := by
    intro v hv
    rcases Finset.mem_union.mp (hsub hv) with hv'|hv'
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv,hv'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv,hv'⟩)
  have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le (g∩e) (g∩f))
  omega

def outgoing (G F : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  incident F (completions G e)

theorem outgoing_card (G F : Finset (Finset V)) (e : Finset V) {D K : ℝ}
    (hD : ((completions G e).card : ℝ) ≤ D) (hK0 : 0 ≤ K)
    (hK : ∀ v, (degree F v : ℝ) ≤ K) : ((outgoing G F e).card : ℝ) ≤ D*K :=
  (incident_card F _ hK).trans (mul_le_mul_of_nonneg_right hD hK0)

def conflict (G F : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  F.filter (fun f => Disjoint e f ∧ ∃ g ∈ G, g ⊆ e ∪ f)

theorem conflict_subset {G F : Finset (Finset V)} (hG : IsTripleSystem G)
    (hF : IsPairSystem F) {e : Finset V} (he : e ∈ F) :
    conflict G F e ⊆ outgoing G F e ∪ F.filter (fun f => e ∈ outgoing G F f) := by
  intro f hf
  obtain ⟨hfF,hdis,g,hgG,hg⟩ := Finset.mem_filter.mp hf
  rcases triple_contains_pair (hF e he) (hF f hfF) (hG g hgG) hg with he'|hf'
  · obtain ⟨v,hve,hvg⟩ := triple_eq_insert_completion hG (hF e he) hgG he'
    have hvf : v ∈ f := (Finset.mem_union.mp (hg (hvg ▸ Finset.mem_insert_self _ _))).resolve_left hve
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨v,mem_completions.mpr ⟨hve,hvg.symm ▸ hgG⟩,Finset.mem_filter.mpr ⟨hfF,hvf⟩⟩)
  · obtain ⟨v,hvf,hvg⟩ := triple_eq_insert_completion hG (hF f hfF) hgG hf'
    have hve : v ∈ e := (Finset.mem_union.mp (hg (hvg ▸ Finset.mem_insert_self _ _))).resolve_right hvf
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hfF,Finset.mem_biUnion.mpr
        ⟨v,mem_completions.mpr ⟨hvf,hvg.symm ▸ hgG⟩,Finset.mem_filter.mpr ⟨he,hve⟩⟩⟩)

theorem outgoing_subset (G F : Finset (Finset V)) (e : Finset V) :
    outgoing G F e ⊆ F := by
  intro f hf
  obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hf
  exact (Finset.mem_filter.mp hv).1

/-- An ordinary averaging argument gives a pair with few conflicting
disjoint pairs, even when individual pair degrees can be large. -/
theorem exists_low_conflict {G F : Finset (Finset V)} (hG : IsTripleSystem G)
    (hF : IsPairSystem F) (hFn : F.Nonempty) {D K : ℝ} (hK0 : 0 ≤ K)
    (hD : ∀ e ∈ F, ((completions G e).card : ℝ) ≤ D)
    (hK : ∀ v, (degree F v : ℝ) ≤ K) :
    ∃ e ∈ F, ((conflict G F e).card : ℝ) ≤ 2*D*K := by
  have hin :
      ∑ e ∈ F, (((F.filter (fun f => e ∈ outgoing G F f)).card) : ℝ) =
        ∑ e ∈ F, ((outgoing G F e).card : ℝ) := by
    have hpoint (e : Finset V) :
        (((F.filter (fun f => e ∈ outgoing G F f)).card) : ℝ) =
          ∑ f ∈ F, if e ∈ outgoing G F f then (1:ℝ) else 0 := by
      simp
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (outgoing_subset G F e)]
    simp
  have hout : ∑ e ∈ F, ((outgoing G F e).card : ℝ) ≤ (F.card : ℝ)*(D*K) := by
    calc
      _ ≤ ∑ _e ∈ F, D*K :=
        Finset.sum_le_sum (fun e he => outgoing_card G F e (hD e he) hK0 hK)
      _ = _ := by simp
  have htotal : ∑ e ∈ F, ((conflict G F e).card : ℝ) ≤ (F.card : ℝ)*(2*D*K) := by
    calc
      _ ≤ ∑ e ∈ F, (((outgoing G F e).card : ℝ) +
          ((F.filter (fun f => e ∈ outgoing G F f)).card : ℝ)) := by
        apply Finset.sum_le_sum
        intro e he
        exact_mod_cast (Finset.card_le_card (conflict_subset hG hF he)).trans
          (Finset.card_union_le _ _)
      _ = 2 * ∑ e ∈ F, ((outgoing G F e).card : ℝ) := by
        rw [Finset.sum_add_distrib,hin,two_mul]
      _ ≤ _ := by nlinarith only [hout]
  by_contra! hn
  obtain ⟨e,he⟩ := hFn
  have hlt := Finset.sum_lt_sum (s:=F) (f:=fun _ => 2*D*K)
    (g:=fun e => ((conflict G F e).card : ℝ))
    (fun f hf => (hn f hf).le) ⟨e,he,hn e he⟩
  simp only [Finset.sum_const, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge htotal) hlt

/-- Pairs whose insertion could interact with inserting e into T. -/
def affected (G F : Finset (Finset V)) (e T : Finset V) : Finset (Finset V) :=
  F.filter (fun f => ¬ Disjoint e f ∨
    ∃ g ∈ G, g ⊆ T ∪ e ∪ f ∧ ¬ Disjoint g e ∧ ¬ Disjoint g f)

/-- Pairs meeting a third vertex of an edge that contains a and h. -/
def throughWitness (G F : Finset (Finset V)) (e : Finset V) (h : V) :
    Finset (Finset V) := e.biUnion (fun a => outgoing G F {a,h})

theorem throughWitness_card (G F : Finset (Finset V)) (e : Finset V) (h : V) {K : ℝ}
    (hK : ∀ v, (degree F v : ℝ) ≤ K) :
    ((throughWitness G F e h).card : ℝ) ≤
      ∑ a ∈ e, ((completions G {a,h}).card : ℝ)*K := by
  calc
    _ ≤ ∑ a ∈ e, ((outgoing G F {a,h}).card : ℝ) := by
      unfold throughWitness
      exact_mod_cast (Finset.card_biUnion_le (s:=e) (t:=fun a => outgoing G F {a,h}))
    _ ≤ _ := Finset.sum_le_sum (fun a _ => incident_card F _ hK)

theorem affected_subset {G F : Finset (Finset V)} (hG : IsTripleSystem G)
    (e T : Finset V) :
    affected G F e T ⊆ incident F e ∪ conflict G F e ∪
      T.biUnion (throughWitness G F e) := by
  intro f hf
  obtain ⟨hfF,hbad⟩ := Finset.mem_filter.mp hf
  by_cases hd : Disjoint e f
  · have hh := hbad.resolve_left (not_not_intro hd)
    obtain ⟨g,hgG,hg,hge,hgf⟩ := hh
    by_cases hu : g ⊆ e ∪ f
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hfF,hd,g,hgG,hu⟩))
    · obtain ⟨h,hg',hn⟩ : ∃ h ∈ g, h ∉ e ∪ f := by
        by_contra! H
        exact hu H
      have hT : h ∈ T := by
        rcases Finset.mem_union.mp (hg hg') with hh|hh
        · rcases Finset.mem_union.mp hh with hh|hh
          · exact hh
          · exact False.elim (hn (Finset.mem_union_left _ hh))
        · exact False.elim (hn (Finset.mem_union_right _ hh))
      obtain ⟨a,ha,hae⟩ : ∃ a ∈ g, a ∈ e := by
        by_contra! H
        exact hge (Finset.disjoint_left.mpr H)
      obtain ⟨v,hv,hvf⟩ : ∃ v ∈ g, v ∈ f := by
        by_contra! H
        exact hgf (Finset.disjoint_left.mpr H)
      have hav : a ≠ v := fun hav => (Finset.disjoint_left.mp hd hae) (hav ▸ hvf)
      have hah : a ≠ h := fun hh => hn (Finset.mem_union_left _ (hh ▸ hae))
      have hvh : v ≠ h := fun hh => hn (Finset.mem_union_right _ (hh ▸ hvf))
      have heq : insert v ({a,h} : Finset V) = g := by
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl|rfl|rfl <;> assumption
        · rw [hG g hgG]
          simp [hah,hvh,Ne.symm hav]
      have hvc : v ∈ completions G {a,h} :=
        mem_completions.mpr ⟨by simp [Ne.symm hav,hvh],heq.symm ▸ hgG⟩
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨h,hT,Finset.mem_biUnion.mpr ⟨a,hae,?_⟩⟩
      exact Finset.mem_biUnion.mpr ⟨v,hvc,Finset.mem_filter.mpr ⟨hfF,hvf⟩⟩
  · obtain ⟨v,hve,hvf⟩ : ∃ v ∈ e, v ∈ f := by
      by_contra! H
      exact hd (Finset.disjoint_left.mpr H)
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨v,hve,Finset.mem_filter.mpr ⟨hfF,hvf⟩⟩))

/-- For a fixed vertex, summing completion counts over its partners
costs at most three times its degree. -/
theorem sum_completion_le_degree {G : Finset (Finset V)} (hG : IsTripleSystem G)
    (a : V) : ∑ h : V, (completions G {a,h}).card ≤ 3*degree G a := by
  let R := G.filter (fun g => a ∈ g)
  have hR : IsTripleSystem R := fun g hg => hG g (Finset.mem_filter.mp hg).1
  have hh (h : V) : (completions G {a,h}).card ≤ degree R h := by
    by_cases hah : a=h
    · subst h
      have hz : completions G {a} = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hc := hG _ (mem_completions.mp hv).2
        by_cases hva : v=a <;> simp [hva] at hc
      simp [hz]
    · rw [completions_card hG _ (by simp [hah])]
      apply Finset.card_le_card
      intro g hg
      obtain ⟨hgG,hsub⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hgG,hsub (by simp)⟩,
        hsub (by simp)⟩
  calc
    _ ≤ ∑ h : V, degree R h := Finset.sum_le_sum (fun h _ => hh h)
    _ = _ := sum_degree_triples hR

end
end TP3.Sharp

