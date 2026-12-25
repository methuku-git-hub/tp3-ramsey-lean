module

public import TP3.CorePairs

@[expose] public section

namespace TP3

attribute [local instance] Classical.propDecidable
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def linkPairs (H : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  (allPairs V).filter (fun e => v ∉ e ∧ insert v e ∈ H)

theorem linkPairs_card (hH : IsTripleSystem H) (v : V) :
    (linkPairs H v).card = degree H v := by
  have heq : (linkPairs H v).image (insert v) = H.filter (fun e => v ∈ e) := by
    ext e
    constructor
    · intro he
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).2.2,by simp⟩
    · intro he
      obtain ⟨heH,hve⟩ := Finset.mem_filter.mp he
      refine Finset.mem_image.mpr ⟨e.erase v,?_,Finset.insert_erase hve⟩
      apply Finset.mem_filter.mpr
      refine ⟨mem_allPairs.mpr ?_,Finset.notMem_erase _ _,?_⟩
      · rw [Finset.card_erase_of_mem hve,hH e heH]
      · rwa [Finset.insert_erase hve]
  have hinj : Set.InjOn (insert v) (linkPairs H v : Set (Finset V)) := by
    intro e he f hf hef
    have he' := (Finset.mem_filter.mp he).2.1
    have hf' := (Finset.mem_filter.mp hf).2.1
    have := congrArg (fun S : Finset V => S.erase v) hef
    simpa [Finset.erase_insert,he',hf'] using this
  rw [degree,← heq,Finset.card_image_of_injOn hinj]

end TP3
