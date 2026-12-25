import MarkerCodes
import MarkerFamily
import MarkerHenkin
import MarkerSelect

/-! Marker, Theorem 1.2, the reduction used by Independent-Classes.tex 125–127.
The closure operations implement the type extension requirements directly.
The model of the complete theory used as a parameter need not be countable. -/

open FirstOrder
open scoped FirstOrder

namespace IU.Ch5.Marker

theorem marker {L : Language.{0,0}} [Countable L.Symbols] (T : L.Theory)
    (complete : T.IsComplete) (n : ℕ) (hu : ¬ Countable (T.CompleteType (Fin n))) :
    ∃ G : (ℕ → RealCode) → NatModel T, Measurable G ∧
      ∀ s t, Set.range s = Set.range t ↔ NatIso (G s) (G t) := by
  obtain ⟨B⟩ := complete.1
  have : Up B ⊨ T := up_model T
  obtain ⟨D,hu'⟩ := codes (B := B) T complete n hu
  have : Infinite (Up B) := by
    by_contra h
    have := not_infinite_iff_finite.mp h
    exact hu' (Set.countable_range _)
  obtain ⟨C⟩ := chooser D
  obtain ⟨f,mf,seed,hp,hc,hforward,hread⟩ := family D C n hu'
  obtain ⟨h,inj,borel,inside,full⟩ := henkin D C
  have fills : ∀ s, Full D s (h s) := full
  obtain ⟨μ,mμ,hm⟩ := borel_model T h inj fills borel
  have int (s) : Internal D (f s) (h (f s)) :=
    inside (f s) _ (Set.Subset.refl _) (seed s) (hp s) (hc s)
  refine ⟨μ ∘ f,mμ.comp mf,fun s t => ⟨fun eq =>
    same_range (hm _) (hm _) (int s) (int t) (fills _) (fills _) (hforward s t eq), ?_⟩⟩
  intro e
  have ee : NatIso (μ (f t)) (μ (f s)) := by
    obtain ⟨d⟩ := e
    exact ⟨@Language.Equiv.symm L ℕ ℕ (μ (f s)).str (μ (f t)).str d⟩
  exact Set.Subset.antisymm
    (hread s t (type_invariant (hm _) (hm _) (int t) (fills _) (hp s) e n))
    (hread t s (type_invariant (hm _) (hm _) (int s) (fills _) (hp t) ee n))

#print axioms marker
end IU.Ch5.Marker
