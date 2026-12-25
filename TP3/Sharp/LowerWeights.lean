module

public import TP3.CorePairs

@[expose] public section

namespace TP3.Sharp

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V]

/-- Distinct red triples share at most one vertex. -/
def Linear (L : Finset (Finset V)) : Prop :=
  ∀ e ∈ L, ∀ f ∈ L, e ≠ f → (e ∩ f).card ≤ 1

theorem linear_subset {A B : Finset (Finset V)} (hB : Linear B) (hAB : A ⊆ B) :
    Linear A := fun e he f hf hn => hB e (hAB he) f (hAB hf) hn

/-- Legal red families among a specified set of allowed triples.
The activity lam is the reciprocal of the number of blue shades. -/
def legal (A : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  A.powerset.filter Linear

@[simp] theorem mem_legal {A L : Finset (Finset V)} :
    L ∈ legal A ↔ L ⊆ A ∧ Linear L := by simp [legal]

theorem legal_subset {A B : Finset (Finset V)} (hAB : A ⊆ B) : legal A ⊆ legal B := by
  intro L hL
  obtain ⟨hsub,hlin⟩ := mem_legal.mp hL
  exact mem_legal.mpr ⟨hsub.trans hAB,hlin⟩

def redWeight (lam : ℝ) (L : Finset (Finset V)) : ℝ := lam^L.card

def redSum (lam : ℝ) (A : Finset (Finset V)) : ℝ :=
  ∑ L ∈ legal A, redWeight lam L

omit [DecidableEq V] in
theorem redWeight_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (L : Finset (Finset V)) :
    0 ≤ redWeight lam L := pow_nonneg hlam _

theorem redSum_mono {lam : ℝ} (hlam : 0 ≤ lam) {A B : Finset (Finset V)} (hAB : A ⊆ B) :
    redSum lam A ≤ redSum lam B :=
  Finset.sum_le_sum_of_subset_of_nonneg (legal_subset hAB)
    (fun L _ _ => redWeight_nonneg hlam L)

theorem redSum_pos {lam : ℝ} (hlam : 0 ≤ lam) (A : Finset (Finset V)) : 0 < redSum lam A := by
  have he : ∅ ∈ legal A := mem_legal.mpr ⟨Finset.empty_subset _,by simp [Linear]⟩
  have h := Finset.single_le_sum (s:=legal A) (f:=redWeight lam)
    (fun L _ => redWeight_nonneg hlam L) he
  simp [redWeight] at h
  exact zero_lt_one.trans_le h

def neighboursOfTriple (A : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  A.filter (fun f => 2 ≤ (e ∩ f).card)

theorem legal_insert_red {A : Finset (Finset V)} {e : Finset V} (he : e ∈ A)
    (he2 : 2 ≤ e.card) {L : Finset (Finset V)}
    (hL : L ∈ legal (A \ neighboursOfTriple A e)) :
    insert e L ∈ legal A ∧ e ∉ L := by
  obtain ⟨hsub,hlin⟩ := mem_legal.mp hL
  have hno (f : Finset V) (hf : f ∈ L) : (e∩f).card ≤ 1 := by
    have hf' := Finset.mem_sdiff.mp (hsub hf)
    have hn : ¬ 2 ≤ (e∩f).card := fun h =>
      hf'.2 (Finset.mem_filter.mpr ⟨hf'.1,h⟩)
    omega
  have hne : e ∉ L := by
    intro h
    have hh := hno e h
    rw [Finset.inter_self] at hh
    omega
  refine ⟨mem_legal.mpr ⟨Finset.insert_subset he (hsub.trans Finset.sdiff_subset),?_⟩,hne⟩
  intro f hf g hg hfg
  rcases Finset.mem_insert.mp hf with hfe|hfL
  · subst f
    rcases Finset.mem_insert.mp hg with hge|hgL
    · exact False.elim (hfg hge.symm)
    · exact hno g hgL
  · rcases Finset.mem_insert.mp hg with hge|hgL
    · subst g
      simpa [Finset.inter_comm] using hno f hfL
    · exact hlin f hfL g hgL hfg

theorem legal_erase_red {A : Finset (Finset V)} {e : Finset V} {L : Finset (Finset V)}
    (hL : L ∈ legal A) (he : e ∈ L) :
    L.erase e ∈ legal (A \ neighboursOfTriple A e) := by
  obtain ⟨hsub,hlin⟩ := mem_legal.mp hL
  refine mem_legal.mpr ⟨?_,linear_subset hlin (Finset.erase_subset _ _)⟩
  intro f hf
  obtain ⟨hne,hfL⟩ := Finset.mem_erase.mp hf
  refine Finset.mem_sdiff.mpr ⟨hsub hfL,?_⟩
  intro hfC
  have h1 := hlin e he f hfL hne.symm
  have h2 := (Finset.mem_filter.mp hfC).2
  omega

/-- Recolouring e. In activity notation this is an exact identity for the
mass of families containing e. -/
theorem redSum_insert_identity (lam : ℝ) {A : Finset (Finset V)} {e : Finset V}
    (he : e ∈ A) (he2 : 2 ≤ e.card) :
    redSum lam A = redSum lam (A.erase e) + lam*redSum lam (A \ neighboursOfTriple A e) := by
  let R := (legal A).filter (fun L => e ∈ L)
  let B := (legal A).filter (fun L => e ∉ L)
  have hB : B = legal (A.erase e) := by
    ext L
    simp only [B,Finset.mem_filter,mem_legal,Finset.subset_erase]
    tauto
  have hred : ∑ L ∈ R, redWeight lam L =
      lam * redSum lam (A \ neighboursOfTriple A e) := by
    unfold redSum
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun L _ => L.erase e) (fun J _ => insert e J) ?_ ?_ ?_ ?_ ?_
    · intro L hL
      exact legal_erase_red (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2
    · intro L hL
      exact Finset.mem_filter.mpr ⟨(legal_insert_red he he2 hL).1,Finset.mem_insert_self _ _⟩
    · intro L hL
      exact Finset.insert_erase (Finset.mem_filter.mp hL).2
    · intro L hL
      exact Finset.erase_insert (legal_insert_red he he2 hL).2
    · intro L hL
      have hcard := Finset.card_erase_add_one (Finset.mem_filter.mp hL).2
      unfold redWeight
      rw [← hcard,pow_succ,mul_comm]
  have hh := Finset.sum_filter_add_sum_filter_not (legal A) (fun L => e ∈ L) (redWeight lam)
  change (∑ L ∈ R, redWeight lam L)+(∑ L ∈ B, redWeight lam L) = redSum lam A at hh
  rw [hred,hB] at hh
  unfold redSum at hh ⊢
  linarith

theorem redSum_erase_loss {lam : ℝ} (hlam : 0 ≤ lam) (A : Finset (Finset V))
    (e : Finset V) (he2 : 2 ≤ e.card) :
    redSum lam A - redSum lam (A.erase e) ≤ lam*redSum lam A := by
  by_cases he : e ∈ A
  · have hh := redSum_insert_identity lam he he2
    have h' := mul_le_mul_of_nonneg_left
      (redSum_mono hlam (Finset.sdiff_subset : A \ neighboursOfTriple A e ⊆ A)) hlam
    linarith
  · rw [Finset.erase_eq_of_notMem he,sub_self]
    exact mul_nonneg hlam (le_of_lt (redSum_pos hlam A))

/-- A union bound obtained by repeatedly deleting allowed triples. -/
theorem redSum_remove_loss {lam : ℝ} (hlam : 0 ≤ lam) (A C : Finset (Finset V))
    (hC : ∀ e ∈ C, 2 ≤ e.card) :
    redSum lam A - redSum lam (A \ C) ≤ (C.card : ℝ)*lam*redSum lam A := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert e C he ih =>
    have hh := ih (fun f hf => hC f (Finset.mem_insert_of_mem hf))
    have h1 := redSum_erase_loss hlam (A\C) e (hC e (Finset.mem_insert_self _ _))
    have h2 := mul_le_mul_of_nonneg_left (redSum_mono hlam (Finset.sdiff_subset : A\C ⊆ A)) hlam
    have heq : A \ insert e C = (A\C).erase e := by
      ext f
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
      tauto
    rw [Finset.card_insert_of_notMem he,Nat.cast_add,Nat.cast_one,heq]
    nlinarith only [hh,h1,h2]

/-- No failure of independence can be imposed by an extra blue
prescription with probability greater than 1−lam/2 under the stated bound. -/
theorem redSum_erase_contract {lam : ℝ} (hlam : 0 ≤ lam) {A : Finset (Finset V)} {e : Finset V}
    (he : e ∈ A) (he2 : 2 ≤ e.card)
    (hc : ((neighboursOfTriple A e).card : ℝ)*lam ≤ 1/2)
    (hC : ∀ f ∈ neighboursOfTriple A e, 2 ≤ f.card) :
    redSum lam (A.erase e) ≤ (1-lam/2)*redSum lam A := by
  have h := redSum_remove_loss hlam A (neighboursOfTriple A e) hC
  have hpos := (redSum_pos hlam A).le
  have hh := mul_le_mul_of_nonneg_right hc hpos
  have hhalf : redSum lam A / 2 ≤ redSum lam (A\neighboursOfTriple A e) := by linarith
  have heq := redSum_insert_identity lam he he2
  have h' := mul_le_mul_of_nonneg_left hhalf hlam
  nlinarith only [h',heq]

theorem neighboursOfTriple_mono {A B : Finset (Finset V)} (hAB : A ⊆ B) (e : Finset V) :
    neighboursOfTriple A e ⊆ neighboursOfTriple B e :=
  Finset.filter_subset_filter _ hAB

theorem redSum_remove_contract {lam : ℝ} (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {A C : Finset (Finset V)} (hCA : C ⊆ A)
    (hA : ∀ e ∈ A, 2 ≤ e.card)
    (hc : ∀ e ∈ A, ((neighboursOfTriple A e).card : ℝ)*lam ≤ 1/2) :
    redSum lam (A \ C) ≤ (1-lam/2)^C.card * redSum lam A := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert e C he ih =>
    have hCA' : C ⊆ A := (Finset.subset_insert _ _).trans hCA
    have heA : e ∈ A := hCA (Finset.mem_insert_self _ _)
    have he' : e ∈ A\C := Finset.mem_sdiff.mpr ⟨heA,he⟩
    have hsub : A\C ⊆ A := Finset.sdiff_subset
    have hcard : ((neighboursOfTriple (A\C) e).card : ℝ) ≤ (neighboursOfTriple A e).card := by
      exact_mod_cast Finset.card_le_card (neighboursOfTriple_mono hsub e)
    have hh : ((neighboursOfTriple (A\C) e).card : ℝ)*lam ≤ 1/2 :=
      (mul_le_mul_of_nonneg_right hcard hlam).trans (hc e heA)
    have hstep := redSum_erase_contract hlam he' (hA e heA) hh
      (fun f hf => hA f (hsub (Finset.mem_filter.mp hf).1))
    have heq : A \ insert e C = (A\C).erase e := by
      ext f
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
      tauto
    rw [heq,Finset.card_insert_of_notMem he,pow_succ]
    calc
      _ ≤ (1-lam/2)*redSum lam (A\C) := hstep
      _ ≤ (1-lam/2)*((1-lam/2)^C.card * redSum lam A) :=
        mul_le_mul_of_nonneg_left (ih hCA') (by linarith)
      _ = _ := by ring

end
end TP3.Sharp

