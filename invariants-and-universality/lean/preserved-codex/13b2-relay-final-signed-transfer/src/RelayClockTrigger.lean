import RelayTileMix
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

def edgeDescription (V : ZFCModel.{0}) (o c z K : V.obj) :=
  ∀ x y, V.atPair K x y ↔ SyntaxAll.Condition V o c z x ∧ SyntaxAll.Condition V o c z y ∧
    StepBelow V o c x y

def genuineTrigger (V : ZFCModel.{0}) (o z A U R L a f F p y : V.obj) :=
  ∃ c T K, (∀ x, V.mem x c ↔ V.sub x o) ∧
    (∀ x, V.mem x T ↔ SyntaxAll.Condition V o c z x) ∧ edgeDescription V o c z K ∧
    trigger V A U R L a f F T K p y

theorem genuine_fo :
    Uniform (fun V s => genuineTrigger V (s 9) (s 10) (s 2) (s 3) (s 4) (s 5)
      (s 6) (s 7) (s 8) (s 1) (s 0)) := by
  unfold genuineTrigger edgeDescription
  repeat first | apply trigger_fo | apply conditionF | apply stepF | apply SyntaxAll.entryF |
    apply subF | apply memF | apply exF | apply allF | apply con | apply SyntaxAll.cond

theorem genuine_iff {W : Stock V} (M : Presentation (tripleOrder W)) :
    genuineTrigger V V.omega V.empty A U R L a f F p y ↔
      trigger V A U R L a f F M.carrier M.edges p y := by
  have m (x) : V.mem x M.carrier ↔ SyntaxAll.Condition V V.omega (C V) V.empty x :=
    (M.valid _).trans (SyntaxAll.condition W).symm
  have k : edgeDescription V V.omega (C V) V.empty M.edges := fun x z =>
    (M.edge _ _).trans (and_congr (SyntaxAll.condition W).symm
      (and_congr (SyntaxAll.condition W).symm Iff.rfl))
  refine ⟨?_,fun i => ⟨C V,M.carrier,M.edges,fun _ => V.laws.power_spec _ _,m,k,i⟩⟩
  rintro ⟨c,T,K,u,t,l,v⟩
  have e : c = C V := V.laws.ext _ _ fun x => (u x).trans (V.laws.power_spec _ _).symm
  subst c
  have h := V.laws.ext _ _ fun x => (t x).trans (m x).symm
  subst T
  obtain ⟨_,_,_,q,r,_,_,j,b,d⟩ := v
  exact ⟨_,_,_,q,r,_,_,j,b,(k _ _).mpr ((l _ _).mp d)⟩

end IU13B2.Dyadic.InternalTree.Loom
