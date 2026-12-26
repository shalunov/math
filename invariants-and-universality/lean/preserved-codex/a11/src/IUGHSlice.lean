import GH.Profile
import IUGHForestBandsA11Countable
import IUGHDimension

/-! The induced graph on a section with its complement left isolated,
and the disjoint union in fixed Borel coordinates. -/
namespace IUA11
open GH Set
noncomputable section
variable {X Y : Type}

def slice (G : SimpleGraph X) (B : Set X) : SimpleGraph X where
  Adj x y := x ∈ B ∧ y ∈ B ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

instance slice_locallyFinite (G : SimpleGraph X) [G.LocallyFinite] (B : Set X) :
    (slice G B).LocallyFinite := fun x =>
  ((Set.toFinite (G.neighborSet x)).subset
    (show (slice G B).neighborSet x ⊆ G.neighborSet x from fun _ h => h.2.2)).fintype

variable [MeasurableSpace X] [MeasurableSpace Y]

def fibers (G : SimpleGraph X) (e : Y ≃ᵐ Par × X) (C : Set (Par × X)) : SimpleGraph Y where
  Adj y z := (e y).1 = (e z).1 ∧ e y ∈ C ∧ e z ∈ C ∧ G.Adj (e y).2 (e z).2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.2.ne rfl⟩

private theorem fibers_neighbors {G : SimpleGraph X} (e : Y ≃ᵐ Par × X)
    (C : Set (Par × X)) (y : Y) :
    (fibers G e C).neighborSet y ⊆
      (fun x => e.symm ((e y).1,x)) '' (G.neighborSet (e y).2) := by
  intro z h
  refine ⟨(e z).2,h.2.2.2,?_⟩
  change e.symm ((e y).1,(e z).2) = z
  rw [h.1,Prod.mk.eta,e.symm_apply_apply]

instance fibers_locallyFinite (G : SimpleGraph X) [G.LocallyFinite]
    (e : Y ≃ᵐ Par × X) (C : Set (Par × X)) :
    (fibers G e C).LocallyFinite := fun y =>
  (((Set.toFinite (G.neighborSet (e y).2)).image _).subset (fibers_neighbors e C y)).fintype

theorem fibers_degree {G : SimpleGraph X} [G.LocallyFinite]
    (e : Y ≃ᵐ Par × X) (C : Set (Par × X)) (k : ℕ)
    (hk : ∀ v, (G.neighborSet v).ncard ≤ k) :
    ∀ y, ((fibers G e C).neighborSet y).ncard ≤ k := by
  intro y
  exact (ncard_le_ncard (fibers_neighbors e C y)
    ((Set.toFinite (G.neighborSet (e y).2)).image _)).trans ((ncard_image_le (Set.toFinite _)).trans (hk _))

end
end IUA11
