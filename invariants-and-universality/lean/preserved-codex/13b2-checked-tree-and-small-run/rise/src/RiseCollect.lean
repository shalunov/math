import RiseRules
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}


theorem dWithKey (V : ZFCModel.{0}) (f x y z : Nat) :
    V.D (fun s => V.atPair (s f) (V.ordered (s x) (s y)) (s z)) := by
  apply D.congr (P := fun s => ∃ t, t = V.ordered (s x) (s y) ∧ V.atPair (s f) t (s z))
  · int16410
  exact fun _ => ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩

theorem dPropagate (V : ZFCModel.{0}) (P L a A : Nat) :
    V.D (fun s => Propagate V (s P) (s L) (s a) (s A)) := by
  have d (i j k l m : Nat) : V.D (fun s => Lift V (s i) (s j) (s k) (s l) (s m)) := by
    obtain ⟨_,u⟩ := liftF i j k l m
    exact ⟨_,u V⟩
  apply D.congr (P := fun s => ∀ Q R x, x = V.succ (s a) →
    Cut V (s P) (s a) Q → Cut V (s P) x R → Lift V Q R (s L) (s a) (s A))
  · unfold Cut early support
    repeat first | apply d | apply D.succEq | apply D.atom | apply D.atPair | apply D.imp
                 | apply D.iff | apply D.both | apply D.some | apply D.every
  exact fun _ => ⟨fun h _ _ => h _ _ _ rfl,by rintro h _ _ _ rfl; apply h⟩

theorem dBoundRule (V : ZFCModel.{0}) (o H P L a f : Nat) :
    V.D (fun s => BoundRule V (s o) (s H) (s P) (s L) (s a) (s f)) := by
  unfold BoundRule Closed Fragment.Step Guard Tuples
  repeat first | apply dPropagate | apply dWithKey | apply D.atMost | apply D.atPair
               | apply D.sub | apply D.atom | apply D.both | apply D.imp
               | apply D.iff | apply D.every

theorem collect_rules (sys : Construction.System V P L T D₀ φ₀ ψ₀)
    (h : Universe V k χ H) (i : V.mem P H) (j : V.mem Y H) (d : Supplies V P Y) :
    ∃ F B, V.Map F V.omegaTwo B ∧ ∀ x, V.mem x V.omegaTwo →
      BoundRule V V.omega H P L x (V.app F x) := by
  let g : GroundRelation V := fun s => BoundRule V (s 0) (s 1) (s 2) (s 3)
  have c : InternallyCodedRelation V g := fun ι x y => dBoundRule V (ι 0) (ι 1) (ι 2) (ι 3) x y
  obtain ⟨B,m⟩ := ground_internal_witness_bound (ground_transitive_cover V) c
    (push V.omega (push H (push P (V.env L)))) V.omegaTwo
  obtain ⟨_,r⟩ := V.relate V.omegaTwo B (push V.omega (push H (push P (V.env L))))
    (fun s => BoundRule V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1)) (by apply dBoundRule)
  obtain ⟨F,z,w⟩ := select r (fun _ u => m _ u (coord_rule sys u h i j d))
  exact ⟨_,_,z,w⟩

end IU13B2.Dyadic.InternalTree.Rise
