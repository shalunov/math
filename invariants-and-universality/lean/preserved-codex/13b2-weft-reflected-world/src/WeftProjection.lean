import WeftSmallReading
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
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}

def InFibre (V : ZFCModel.{0}) (P a : V.obj) (G : Set V.obj) (p : V.obj) :=
  V.mem p P ∧ ∃ q ∈ G, Bank13B2.Prefix V p a q

theorem dense_fibre (it : Iteration V P L T D₀) (i : V.mem a V.omegaTwo)
    (c : Cut V P a Q) (g : Meets V Q L G) (d : DenseOn V P L D)
    (v : InFibre V P a G p) :
    ∃ y, InFibre V P a G y ∧ V.atPair L y p ∧ V.mem y D := by
  obtain ⟨p₀,q,h,w⟩ := v
  obtain ⟨B,b⟩ := V.cut Q (push Q (push L (push q (push D (push p (V.env a))))))
    (fun s => ¬ Bank13B2.common V (s 1) (s 2) (s 0) (s 3) ∨
      ∃ r, V.mem r (s 4) ∧ V.atPair (s 2) r (s 5) ∧ Bank13B2.Prefix V r (s 6) (s 0))
    (by unfold Bank13B2.common Bank13B2.Prefix; int16410)
  change ∀ x, V.mem x B ↔ V.mem x Q ∧ (¬ Bank13B2.common V Q L x q ∨
    ∃ r, V.mem r D ∧ V.atPair L r p ∧ Bank13B2.Prefix V r a x) at b
  have bd : DenseOn V Q L B := by
    refine ⟨fun _ x => ((b _).mp x).1,?_⟩
    intro x x₀
    by_cases z : Bank13B2.common V Q L x q
    · obtain ⟨y,y₀,y₁,y₂⟩ := z
      obtain ⟨y₃,y₄⟩ := (c _).mp y₀
      obtain ⟨m,t,l,k⟩ := (it.projections.restrict _ i _ _ p₀ w).2.2.2 _ y₃ y₄ y₂
      obtain ⟨r,r₀,r₁⟩ := d.2 _ t
      obtain ⟨s,j⟩ := prefix_exists V r a
      have r₂ := d.1 _ r₀
      have x₁ := (c _).mp x₀
      obtain ⟨s₀,_,e,_⟩ := it.projections.restrict _ i _ _ r₂ j
      exact ⟨s,(b _).mpr ⟨(c _).mpr ⟨s₀,prefix_early j⟩,.inr
        ⟨r,r₀,it.transitive _ _ _ r₂ t p₀ r₁ l,j⟩⟩,e _ x₁.1 x₁.2
          (it.transitive _ _ _ r₂ y₃ x₁.1 (it.transitive _ _ _ r₂ t y₃ r₁ k) y₁)⟩
    exact ⟨x,(b _).mpr ⟨x₀,.inl z⟩,(cut_order it.orderOn c).refl _ x₀⟩
  obtain ⟨x,u,x₀⟩ := g.meets _ bd
  obtain ⟨y,k,l,m⟩ := g.directed _ _ x₀ h
  obtain ⟨r,j,r₁,r₂⟩ := ((b _).mp u).2.resolve_left fun z => z ⟨y,g.inside _ k,l,m⟩
  exact ⟨r,⟨d.1 _ j,x,x₀,r₂⟩,r₁,j⟩

end IU13B2.Dyadic.InternalTree.Loom
