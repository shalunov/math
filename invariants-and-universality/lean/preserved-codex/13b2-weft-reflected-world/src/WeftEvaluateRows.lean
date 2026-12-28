import WeftNodeRows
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

theorem circuit_height (n : nodeBank V N) (a : admissibleNodes V (C V) N V.omega A)
    (h : localRows V A L K) : ∃ δ f, V.mem δ V.omegaOne ∧ Circuit V A L δ f := by
  obtain ⟨f,δ,d,m,q⟩ := node_heights n a
  refine ⟨δ,f,d,a.2.1,m,?_⟩
  intro i j b c e
  obtain ⟨α,B,Y,u,rfl,_,_,r,_,w,_⟩ := h _ b
  obtain ⟨β',D,_,_,rfl,_⟩ := h _ c
  rw [q _ _ c,q _ _ b]
  exact r _ _ ((w _ c).mp e)

theorem evaluation_set (V : ZFCModel.{0}) (A : V.obj) (t : V.obj) :
    ∃ F, ∀ α B, V.atPair A α B → (V.atPair F α B ↔ V.mem t B) := by
  obtain ⟨F,w⟩ := V.cut A (V.env t)
    (fun s => ∃ α B, s 0 = V.ordered α B ∧ V.mem (s 1) B) (by int16410)
  refine ⟨F,?_⟩
  intro α B b
  refine (w _).trans ⟨?_,fun v => ⟨b,α,B,rfl,v⟩⟩
  rintro ⟨_,_,_,e,v⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact v

theorem settle_rows (h : localRows V A L K) (m : V.mem t (C V))
    (w : ∀ α B, V.atPair A α B → (V.atPair F α B ↔ V.mem t B)) :
    Settled V A L K t A F := by
  refine ⟨⟨refl _,fun _ _ _ i _ => i⟩,?_⟩
  intro i b
  obtain ⟨α,B,Y,u,rfl,a,_,_,e,p,q⟩ := h _ b
  apply (w _ _ b).trans
  apply (e _ m).trans
  refine and_congr (not_congr (exists_congr fun _ => and_congr_right fun y =>
    (q _ ((V.laws.power_spec _ _).mp m _ y)).symm)) (not_congr ?_)
  constructor
  · rintro ⟨β',D,r,l⟩
    have c := a _ r
    exact ⟨_,c,(p _ c).mpr r,(w _ _ c).mpr l⟩
  rintro ⟨j,c,r,l⟩
  obtain ⟨β',D,_,_,rfl,_⟩ := h _ c
  exact ⟨β',D,(p _ c).mp r,(w _ _ c).mp l⟩

end IU13B2.Dyadic.InternalTree.Loom
