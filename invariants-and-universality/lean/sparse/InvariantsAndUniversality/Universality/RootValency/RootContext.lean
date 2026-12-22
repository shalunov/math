module

public import InvariantsAndUniversality.Universality.RootValency.RootDecoder
public import Mathlib.Data.Fintype.Card

@[expose] public section

universe u
open scoped Cardinal

namespace IU.Root

variable {V W : Type u}

/-- Finite valency preservation for an injective edge-map fills the actual host star. -/
theorem fillsStar_of_finite (G : SimpleGraph V) (H : SimpleGraph W) (f : G →g H)
    (hf : Function.Injective f) (hval : PreservesValency G H f) (x : V)
    [Finite (G.neighborSet x)] : FillsStar G H f x := by
  let k : G.neighborSet x → H.neighborSet (f x) :=
    fun y => ⟨f y.1, f.map_adj y.2⟩
  have hk : Function.Injective k := by
    intro y z h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  obtain ⟨e⟩ : Nonempty ((G.neighborSet x) ≃ (H.neighborSet (f x))) :=
    Cardinal.lift_mk_eq'.mp (by simpa [valency] using hval x)
  have hsur : Function.Surjective k := hk.surjective_of_finite e
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact f.map_adj hy
  · intro y hy
    obtain ⟨z, hz⟩ := hsur ⟨y, hy⟩
    exact ⟨z, z.2, congrArg Subtype.val hz⟩

/-- All coordinates are read from the image of one root under one exact embedding.
The containing graph has no global degree cap. -/
theorem simultaneousReadout {I : Type u} {A : I → Type u}
    (G : ∀ i, SimpleGraph (A i)) (T : SimpleGraph V) (H : SimpleGraph W)
    (f : T ↪g H) (hf : PreservesValency T H f)
    (b : I → Cardinal.{u}) (r : V) (a : I → V) (liftGuest : ∀ i, G i ↪g T)
    (hb : ∀ i, ℵ₀ ≤ b i) (hr : ∀ i, valency T r ≤ b i)
    (ha : ∀ i, valency T (a i) = b i)
    (hedge : ∀ i, T.Adj r (a i))
    (hne : ∀ i x, liftGuest i x ≠ r)
    (hnbr : ∀ i x, T.Adj (a i) (liftGuest i x)) :
    ∀ i, Cardinal.mk (RootVertex H (f r) (b i)) ≤ b i ∧
      Nonempty (G i ↪g rootDecode H (f r) (b i)) := by
  intro i
  refine ⟨mk_rootVertex_le H (f r) (b i) (hb i) ?_, ⟨?_⟩⟩
  · rw [← hf r]
    exact hr i
  · exact intoRootDecode (G i) H (f.comp (liftGuest i)) (f r) (f (a i)) (b i)
      (f.toHom.map_adj (hedge i)) ((hf (a i)).symm.trans (ha i))
      (fun x hx => hne i x (f.injective hx)) (fun x => f.toHom.map_adj (hnbr i x))

#print axioms fillsStar_of_finite
#print axioms simultaneousReadout

end IU.Root
