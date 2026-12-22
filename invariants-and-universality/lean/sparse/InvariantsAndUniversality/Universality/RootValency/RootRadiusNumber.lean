module

public import InvariantsAndUniversality.Universality.RootValency.RootNumber
public import InvariantsAndUniversality.Universality.RootValency.ForkRadius

@[expose] public section

universe u
open scoped Cardinal

namespace IU.Root

variable {I : Type u} [Nonempty I] {κ : Cardinal.{u}} {b : I → Cardinal.{u}}

theorem scalesNontrivial (s : Scales I κ b) : Nontrivial I := by
  classical
  by_contra hn
  have : Subsingleton I := not_nontrivial_iff_subsingleton.mp hn
  let i : I := Classical.ofNonempty
  have hle : (⨆ j, b j) ≤ b i :=
    ciSup_le (fun j => (congrArg b (Subsingleton.elim j i)).le)
  rw [s.cofinal] at hle
  exact (not_lt_of_ge hle) (s.below i)

theorem packConnected (s : Scales I κ b) (X : Tuple b) :
    (pack s X).base.graph.Connected :=
  SimpleGraph.Connected.map (packIso s X).toHom (packIso s X).surjective
    (fork_connected (fun i => (X i).graph) (Pad b))

theorem packRadius (s : Scales I κ b) (X : Tuple b) :
    (pack s X).base.graph.radius = 2 := by
  have := scalesNontrivial s
  rw [iso_radius (packIso s X)]
  apply fork_radius_two
  intro i
  apply Cardinal.mk_ne_zero_iff.mp
  rw [Cardinal.mk_out]
  exact (Cardinal.aleph0_pos.trans_le (s.infinite i)).ne'

/-- The canonical test class consists entirely of connected size-`κ) graphs of radius two,
with the strict ambient degree cap, and gives precisely the jointly rooted cover number. -/
theorem rootedUnsubdividedInternal (s : Scales I κ b) (c : Cardinal.{u}) :
    Order.cof (Tuple b) ≤ c ↔
      CofinalAt (fun (X : Tuple b) (Y : CappedPointed κ) =>
        RootedValEmb (pack s X) Y.1) c := by
  rw [orderCof_le_iff_cofinalAt]
  exact ⟨
    cofinalAt_of_coding id (fun X => ⟨pack s X, packDegree s X⟩)
      (fun _ _ h => packUpper s h) c,
    cofinalAt_of_coding id (fun Y => read s Y.1) (fun _ _ h => packLower s h) c⟩

/-- The exact scoped rooted, unsubdivided, induced clause, with both host conventions.
The argument `s` is met by the cofinal set of b's in the printed singular statement. -/
theorem uni_val_root_rooted_induced (s : Scales I κ b) :
    (∀ X : Tuple b, Cardinal.mk (pack s X).base.verts = κ ∧
      (pack s X).base.graph.Connected ∧ (pack s X).base.graph.radius = 2 ∧
      ∀ x, valency (pack s X).base.graph x < κ) ∧
    (∀ c : Cardinal.{u}, Order.cof (Tuple b) ≤ c ↔
      CofinalAt (fun (X : Tuple b) (Y : CappedPointed κ) =>
        RootedValEmb (pack s X) Y.1) c) ∧
    (∀ c : Cardinal.{u}, Order.cof (Tuple b) ≤ c ↔
      CofinalAt (fun (X : Tuple b) (Y : PointedCode κ) =>
        RootedValEmb (pack s X) Y) c) :=
  ⟨fun X => ⟨packSize s X, packConnected s X, packRadius s X, packDegree s X⟩,
    rootedUnsubdividedInternal s, rootedUnsubdividedCover s⟩

#print axioms uni_val_root_rooted_induced

end IU.Root
