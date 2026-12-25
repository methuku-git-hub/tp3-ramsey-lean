module

public import TP3.StructuredIndependence
public import TP3.CoreVertexRestriction

@[expose] public section

namespace TP3

attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem vertexRestriction_independentPairs {H : Finset (Finset V)} (T : Finset V)
    (hind : IndependentPairNeighborhoods (induced H T)) :
    IndependentPairNeighborhoods (vertexRestriction H T) := by
  intro a b x y hxy hx hy e he hsub
  have hmem (f : Finset T) (hf : f ∈ vertexRestriction H T) :
      f.image Subtype.val ∈ induced H T :=
    Finset.mem_filter.mpr ⟨(mem_vertexRestriction H T f).mp hf,vertex_image_subset T f⟩
  apply hind a.val b.val x.val y.val (fun hh => hxy (Subtype.ext hh))
    (by simpa using hmem _ hx) (by simpa using hmem _ hy)
    (e.image Subtype.val) (hmem e he)
  simpa using Finset.image_subset_image hsub

/-- Apply the proved structured bound on the extracted vertex set itself. -/
theorem structured_independence_on_set (H : Finset (Finset V)) (hH : IsTripleSystem H)
    (hfree : ¬ HasTightPath H) (T : Finset V) (hT : T.Nonempty)
    (hind : IndependentPairNeighborhoods (induced H T))
    (L : ℝ) (hL : 100 ≤ L)
    (hdegree : ∀ x, (degree (induced H T) x : ℝ) ≤ Real.exp (12*L)) :
    ∃ I ⊆ T, Independent H I ∧
      (T.card : ℝ)*Real.sqrt L*Real.exp (-6*L)/100 ≤ I.card := by
  have hN : 0 < Fintype.card T := by simpa using Finset.card_pos.mpr hT
  obtain ⟨I,hI,hsize⟩ := structured_independence_exponential (vertexRestriction H T)
    (vertexRestriction_triples hH T) (vertexRestriction_pathFree hfree T)
    (vertexRestriction_independentPairs T hind) hN L hL (fun x =>
      (by exact_mod_cast vertexRestriction_degree H T x :
        (degree (vertexRestriction H T) x : ℝ) ≤ degree (induced H T) x.val).trans (hdegree x.val))
  refine ⟨I.image Subtype.val,vertex_image_subset T I,vertexRestriction_independent hI,?_⟩
  simpa only [Fintype.card_coe,Finset.card_image_of_injective _ Subtype.val_injective] using hsize

end TP3
