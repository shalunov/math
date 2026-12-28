import RelaySlotTransferAll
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

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def readsBefore (V : ZFCModel.{0}) (F a v y : V.obj) :=
  ∃ Q, Cut V F a Q ∧ interpret V Q v = y

theorem interpreted_fo (Q v y : Nat) :
    Uniform (fun V s => interpret V (s Q) (s v) = s y) := by
  have u : Uniform (fun V s => ∃ H R g, V.isTrans H ∧ V.mem (s v) H ∧
      graphEvaluation V H (s Q) R g ∧ V.atPair g (s v) (s y)) := by
    
    repeat first | apply ge_fo | apply con | apply allF | apply toF | apply exF |
      apply memF | apply SyntaxAll.entryF
  refine SyntaxAll.change u ?_
  intro V s
  constructor
  · rintro ⟨_,_,_,t,m,l,r⟩
    exact ((interprets _ _ _).choose_spec _ _ _ ((ge_iff t).mp l) m).symm.trans
      (map_at ((ge_iff t).mp l).map r)
  intro h
  obtain ⟨H,t,m⟩ := ground_transitive_cover V (s v)
  obtain ⟨R,g,l⟩ := Read.evaluate t (s Q)
  have e := ((interprets V (s Q) (s v)).choose_spec _ _ _ l m).trans h
  exact ⟨_,_,_,t,m,(ge_iff t).mpr l,e ▸ (l.map.2 _ m).2⟩

theorem readsBefore_fo (F a v y : Nat) :
    Uniform (fun V s => readsBefore V (s F) (s a) (s v) (s y)) := by
  unfold readsBefore
  repeat first | apply cutF | apply interpreted_fo | apply con | apply exF

theorem readsBefore.only (c : Cut V F a Q) : readsBefore V F a v y ↔ interpret V Q v = y :=
  ⟨fun ⟨_,d,l⟩ => Rise.cut_unique d c ▸ l,fun l => ⟨Q,c,l⟩⟩

def observedAt (V : ZFCModel.{0}) (F a y : V.obj) :=
  ∃ p v, V.mem p F ∧ V.atPair p a v ∧ readsBefore V F a v y

theorem observedAt_fo (F a y : Nat) :
    Uniform (fun V s => observedAt V (s F) (s a) (s y)) := by
  unfold observedAt
  repeat first | apply readsBefore_fo | apply con | apply exF | apply memF | apply SyntaxAll.entryF

end IU13B2.Dyadic.InternalTree.Loom
