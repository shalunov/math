import ShuttleTape
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem ordinal_tape_unique {R' β' : V.obj} (w : Tape V α X R β₀ f) (v : Tape V α Y R' β' g) :
    X = Y ∧ β₀ = β' ∧ f = g := by
  have h := V.laws.ext X Y (fun x => (w.square.2.1 x).trans (v.square.2.1 x).symm)
  subst Y
  have eq (x) (i : V.mem x X) : V.app f x = V.app g x := by
    obtain ⟨D,k⟩ := V.cut X (push f (V.env g))
      (fun s => ∃ y z, V.atPair (s 1) (s 0) y ∧ V.atPair (s 2) (s 0) z ∧ y ≠ z) (by int16410)
    have q (b) (j : V.mem b X) : V.mem b D ↔ V.app f b ≠ V.app g b := by
      rw [k]
      refine ⟨?_,fun e => ⟨j,_,_,(w.map.2 _ j).2,(v.map.2 _ j).2,e⟩⟩
      rintro ⟨_,_,_,m,n,e⟩
      erw [map_at w.map m,map_at v.map n]
      exact e
    by_contra b
    obtain ⟨p,l,d⟩ := square_first w.square (S := D)
      (fun _ u => ((k _).mp u).1) ((q _ i).mpr b)
    have p₀ := ((k _).mp l).1
    apply (q _ p₀).mp l
    apply V.laws.ext
    intro z
    rw [(w.previous _ _ p₀ (w.map.2 _ p₀).2).2,(v.previous _ _ p₀ (v.map.2 _ p₀).2).2]
    apply exists_congr
    intro y
    apply and_congr_right
    intro r
    have edge := (w.square.2.2.2 p y p₀ r).trans (v.square.2.2.2 p y p₀ r).symm
    rw [←edge]
    apply and_congr_right
    intro e
    have t : V.app f y = V.app g y := Classical.byContradiction fun a =>
      d _ ((q _ r).mpr a) e
    exact ⟨fun m => (t.symm.trans (map_at w.map m)) ▸ (v.map.2 _ r).2,
      fun m => (t.trans (map_at v.map m)) ▸ (w.map.2 _ r).2⟩
  refine ⟨rfl,V.laws.ext _ _ ?_,V.laws.ext _ _ ?_⟩
  · intro x
    constructor
    · intro i
      obtain ⟨_,j,rfl⟩ := w.onto _ i
      rw [eq _ j]
      exact (v.map.2 _ j).1
    intro i
    obtain ⟨_,j,rfl⟩ := v.onto _ i
    rw [←eq _ j]
    exact (w.map.2 _ j).1
  intro x
  constructor
  · intro i
    obtain ⟨_,j,rfl⟩ := w.map.1 _ i
    rw [eq _ j]
    exact (v.map.2 _ j).2
  intro i
  obtain ⟨_,j,rfl⟩ := v.map.1 _ i
  rw [←eq _ j]
  exact (w.map.2 _ j).2

end IU13B2.Dyadic.InternalTree.Loom
