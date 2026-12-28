import RelayBoundLogic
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem wiBall (n : Nat) {P : LocalFact} (p : witnessed P) :
    witnessed (fun V r => ∀ x, V.mem x (r n) → P V (push x r)) := by
  obtain ⟨a,u,v⟩ := p
  refine ⟨.all (.imp (.mem 0 (n+1)) a),?_,?_⟩
  · intro V r f h
    exact fun x i => u V _ (f.prepend x) (h x i)
  intro V H h r m z x i
  have j := h _ (m n) x i
  exact v V H h _ (in_push r m j) (z x j i)

theorem wiImp {P Q : LocalFact} (p : codesIn fun V _ r => P V r) (q : witnessed Q) :
    witnessed (fun V r => P V r → Q V r) := by
  obtain ⟨a,u,v⟩ := q
  exact ⟨.imp p.choose a,
    fun V r f z i => u V r f (z ((finiteSlots.full p f).mp i)),
    fun V H h r m z i => v V H h r m (z ((p.choose_spec V H h r m).mpr i))⟩

theorem ciAddr (π i j n : Nat) : codesIn (fun V _ r =>
    Address V (r π) (r i) (r j) (r n)) := by
  apply ciChange (ciSome (ciAnd (ciOrdered 0 (i+1) (j+1)) (ciEntry (π+1) 0 (n+1))))
  intro V H h r m
  exact ⟨fun ⟨t,_,a⟩ => ⟨t,a⟩,fun ⟨t,a⟩ =>
    ⟨t,(Fragment.components h (h _ (m π) _ a.2)).1,a⟩⟩

theorem ciDataBit (π t i j : Nat) : codesIn (fun V _ r =>
    Bit V (r π) (r t) (r i) (r j)) :=
  ciBex t (ciAddr (π+1) (i+1) (j+1) 0)

theorem addr_inside (h : V.isTrans H) (m : V.mem π H) (a : Address V π i j n) :
    V.mem n H := by
  obtain ⟨_,_,b⟩ := a
  exact (Fragment.components h (h _ m _ b)).2

theorem ciPosition (π d i j n m : Nat) : codesIn (fun V _ r =>
    Position V (r π) (r d) (r i) (r j) (r n) (r m)) := by
  apply ciChange (ciSome (ciSome (ciAnd (ciAddr (π+2) (d+2) (i+2) 1)
    (ciAnd (ciAddr (π+2) (j+2) (n+2) 0) (ciAddr (π+2) 1 0 (m+2))))))
  intro V H h r g
  exact ⟨fun ⟨x,_,y,_,a⟩ => ⟨x,y,a⟩,fun ⟨x,y,a⟩ =>
    ⟨x,addr_inside h (g π) a.1,y,addr_inside h (g π) a.2.1,a⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
