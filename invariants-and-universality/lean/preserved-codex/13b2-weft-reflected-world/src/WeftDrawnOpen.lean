import WeftDrawnWords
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
variable {P₀ Q₁ : V.obj → Prop} {Φ : V.obj → V.obj → Prop}

def patch (V : ZFCModel.{0}) (C₀ B k u x : V.obj) :=
  Inside V C₀ B k u ∧ MatchesWord V x u k

theorem drawn_open (a : Panel V N S) (b : COpen V B) :
    drawn V S (fun x => V.mem x B) := by
  obtain ⟨W,h,c⟩ := words V
  obtain ⟨R,r⟩ := V.relate V.omega (C V) (push (C V) (push B (V.env W)))
    (fun s => ∃ u, V.mem u (s 4) ∧ patch V (s 2) (s 3) (s 0) u (s 1))
    (by unfold patch Inside MatchesWord; int16410)
  change V.Rel V.omega (C V) R
    (fun k x => ∃ u, V.mem u W ∧ patch V (C V) B k u x) at r
  refine drawn_congr (drawn_some a (refl_bound V _) r ?_) ?_
  · intro k m
    obtain ⟨T,d⟩ := V.relate W (C V) (push (C V) (push B (V.env k)))
      (fun s => patch V (s 2) (s 3) (s 4) (s 0) (s 1))
      (by unfold patch Inside MatchesWord; int16410)
    change V.Rel W (C V) T (patch V (C V) B k) at d
    exact drawn_some a c d fun u _ => drawn_and a (drawn_const a _) (drawn_word a m u)
  intro x i
  constructor
  · rintro ⟨_,_,_,_,p,q⟩
    exact p _ i q
  intro t
  obtain ⟨k,m,l⟩ := b.2 _ t
  obtain ⟨u,w⟩ := V.cut k (V.env x) (fun s => V.mem (s 0) (s 1)) (by int16410)
  have e : MatchesWord V x u k := fun _ v => ((w _).trans (and_iff_right v)).symm
  exact ⟨k,m,u,(h _).mpr ⟨k,m,fun _ p => ((w _).mp p).1⟩,
    fun _ j z => l _ j (fun _ p => (e _ p).trans (z _ p).symm),e⟩

end IU13B2.Dyadic.InternalTree.Loom
