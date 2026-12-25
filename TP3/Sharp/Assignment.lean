module

public import TP3.CorePairs

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Assign each triple to a vertex opposite a pair of maximum codegree. -/
theorem exists_assignment {H : Finset (Finset V)} (hH : IsTripleSystem H) [Nonempty V] :
    ∃ owner : Finset V → V, ∀ g ∈ H, owner g ∈ g ∧
      ∀ v ∈ g, (completions H (g.erase v)).card ≤ (completions H (g.erase (owner g))).card := by
  have hex (g : Finset V) : ∃ x : V, g ∈ H → x ∈ g ∧
      ∀ v ∈ g, (completions H (g.erase v)).card ≤ (completions H (g.erase x)).card := by
    by_cases hg : g ∈ H
    · have hne : g.Nonempty := Finset.card_pos.mp (by rw [hH g hg]; decide)
      obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image g
        (fun v => (completions H (g.erase v)).card) hne
      exact ⟨x,fun _ => ⟨hx,hmax⟩⟩
    · exact ⟨Classical.choice inferInstance,fun hh => False.elim (hg hh)⟩
  choose owner h using hex
  exact ⟨owner,h⟩

/-- A graph representing triples assigned to x. -/
def assigned (G : Finset (Finset V)) (owner : Finset V → V) (x : V) :
    Finset (Finset V) :=
  (allPairs V).filter (fun e => x ∉ e ∧ insert x e ∈ G ∧ owner (insert x e)=x)

@[simp] theorem mem_assigned {G : Finset (Finset V)} {owner : Finset V → V}
    {x : V} {e : Finset V} : e ∈ assigned G owner x ↔
      e.card=2 ∧ x ∉ e ∧ insert x e ∈ G ∧ owner (insert x e)=x := by simp [assigned]

theorem assigned_pairs (G : Finset (Finset V)) (owner : Finset V → V) (x : V) :
    IsPairSystem (assigned G owner x) := fun _ he => (mem_assigned.mp he).1

theorem assigned_degree_le_codegree {H G : Finset (Finset V)} (hH : IsTripleSystem H)
    (hGH : G ⊆ H) (owner : Finset V → V) (x v : V) (hxv : x ≠ v) :
    degree (assigned G owner x) v ≤ codegree H x v := by
  change ((assigned G owner x).filter (fun e => v ∈ e)).card ≤ _
  unfold codegree
  rw [← completions_pair, completions_card hH _ (by simp [hxv])]
  apply Finset.card_le_card_of_injOn (fun f => insert x f)
  · intro f hf
    obtain ⟨hf',hv⟩ := Finset.mem_filter.mp hf
    obtain ⟨_,_,hG,_⟩ := mem_assigned.mp hf'
    exact Finset.mem_filter.mpr ⟨hGH hG,by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl <;> simp [hv]⟩
  · intro f hf g hg heq
    have hf' := (mem_assigned.mp (Finset.mem_filter.mp hf).1).2.1
    have hg' := (mem_assigned.mp (Finset.mem_filter.mp hg).1).2.1
    have h := congrArg (fun T : Finset V => T.erase x) heq
    simpa [Finset.erase_insert hf',Finset.erase_insert hg'] using h

theorem assigned_degree {H G : Finset (Finset V)} (hH : IsTripleSystem H)
    (hfree : ¬ HasTightPath H) (hGH : G ⊆ H) (owner : Finset V → V)
    (howner : ∀ g ∈ H, owner g ∈ g ∧ ∀ v ∈ g,
      (completions H (g.erase v)).card ≤ (completions H (g.erase (owner g))).card)
    (x v : V) : degree (assigned G owner x) v ≤ 2 := by
  by_cases hzero : degree (assigned G owner x) v = 0
  · simp [hzero]
  have hpos : (0:ℕ) < degree (assigned G owner x) v := Nat.pos_of_ne_zero hzero
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hpos
  obtain ⟨hfM,hvf⟩ := Finset.mem_filter.mp hf
  obtain ⟨hfc,hxf,hG,ho⟩ := mem_assigned.mp hfM
  have hxv : x ≠ v := fun h => hxf (h ▸ hvf)
  have hgH := hGH hG
  -- the second endpoint can be named a, with f = {v,a}
  obtain ⟨b,hb⟩ : ∃ b : V, b ≠ v ∧ f = {v,b} := by
    obtain ⟨u,w,huw,hf_eq⟩ := Finset.card_eq_two.mp hfc
    have h := hf_eq ▸ hvf
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨w,huw.symm,hf_eq⟩
    · exact ⟨u,huw,by rw [hf_eq,Finset.pair_comm]⟩
  obtain ⟨hbv,hfb⟩ := hb
  have hxb : x ≠ b := fun h => hxf (h ▸ (hfb ▸ (by simp : b ∈ ({v,b} : Finset V))))
  have hhigh : codegree H x v ≤ 2 := by
    by_cases hh : 3 ≤ codegree H v b
    · have htr : ({v,b,x} : Finset V) ∈ H := by
        rw [triple_rotate v b x]
        simpa [hfb] using hgH
      have hh' := (high_pair_codegrees hH hfree hh htr).1
      rw [codegree_comm H x v,hh']
      decide
    · have hmax := (howner _ hgH).2 b (Finset.mem_insert_of_mem (hfb ▸ (by simp : b∈({v,b}:Finset V))))
      rw [ho,Finset.erase_insert hxf,hfb] at hmax
      have heq : (insert x ({v,b} : Finset V)).erase b = {x,v} := by
        ext w
        simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
        aesop
      rw [heq,completions_pair,completions_pair] at hmax
      unfold codegree at hh ⊢
      omega
  exact (assigned_degree_le_codegree hH hGH owner x v hxv).trans hhigh

/-- Remove triples containing any pair of codegree above the cutoff. -/
def heavy (H : Finset (Finset V)) (D : ℝ) : Finset (Finset V) :=
  (allPairs V).filter (fun e => D < ((completions H e).card : ℝ))

def low (H : Finset (Finset V)) (D : ℝ) : Finset (Finset V) :=
  H.filter (fun g => Independent (heavy H D) g)

theorem heavy_pairs (H : Finset (Finset V)) (D : ℝ) : IsPairSystem (heavy H D) :=
  fun _ he => mem_allPairs.mp (Finset.mem_filter.mp he).1

theorem low_subset (H : Finset (Finset V)) (D : ℝ) : low H D ⊆ H :=
  Finset.filter_subset _ _

theorem low_codegree (H : Finset (Finset V)) {D : ℝ} (hD : 0 ≤ D)
    (e : Finset V) (he : e.card=2) :
    ((completions (low H D) e).card : ℝ) ≤ D := by
  by_cases hh : e ∈ heavy H D
  · have hz : completions (low H D) e = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have h := (Finset.mem_filter.mp (mem_completions.mp hv).2).2
      exact h e hh (Finset.subset_insert v e)
    simpa [hz] using hD
  · have hh' : ((completions H e).card : ℝ) ≤ D := by
      exact le_of_not_gt (fun hlt => hh (Finset.mem_filter.mpr ⟨mem_allPairs.mpr he,hlt⟩))
    exact (by exact_mod_cast Finset.card_le_card (completions_mono (low_subset H D) e) :
      ((completions (low H D) e).card : ℝ) ≤ (completions H e).card).trans hh'

theorem heavy_card (H : Finset (Finset V)) (hH : IsTripleSystem H) (D : ℝ) :
    (heavy H D).card * D ≤ 3*(H.card : ℝ) := by
  calc
    _ = ∑ _e ∈ heavy H D, D := by simp
    _ ≤ ∑ e ∈ heavy H D, ((completions H e).card : ℝ) :=
      Finset.sum_le_sum (fun e he => (Finset.mem_filter.mp he).2.le)
    _ ≤ ∑ e ∈ allPairs V, ((completions H e).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by exact_mod_cast sum_completions hH

theorem low_and_heavy_independent {H : Finset (Finset V)} {D : ℝ} {S : Finset V}
    (hl : Independent (low H D) S) (hh : Independent (heavy H D) S) :
    Independent H S := by
  intro e he hsub
  have he' : e ∈ low H D := Finset.mem_filter.mpr ⟨he, independent_mono hh hsub⟩
  exact hl e he' hsub

end
end TP3.Sharp

