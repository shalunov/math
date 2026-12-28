import RelayNode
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

theorem ciAppend (z r : Nat) : codesIn (fun V _ t => Append V (t z) (t r)) := by
  apply ciChange (ciSome (ciSome (ciSome (ciSome (ciAnd (ciOrdered (z+4) 3 2) (ciAnd (ciOrdered (r+4) 1 0)
      (ciAnd (ciSucc 3 1) (ciSub 2 0))))))))
  intro V H h t k
  constructor
  · exact fun ⟨_,_,_,_,_,_,_,_,l⟩ => ⟨_,_,_,_,l⟩
  rintro ⟨_,_,_,_,a,b,l⟩
  obtain ⟨i,j⟩ := Fragment.components h ((congrArg (fun x => V.mem x H) a).mp (k z))
  obtain ⟨d,e⟩ := Fragment.components h ((congrArg (fun x => V.mem x H) b).mp (k r))
  exact ⟨_,i,_,j,_,d,_,e,a,b,l⟩

def trails (V : ZFCModel.{0}) (o T L z : V.obj) :=
  ∃ n f m, z = V.ordered n f ∧ V.mem n o ∧ V.mem m o ∧ m = V.succ n ∧ V.Map f m T ∧
    ∀ i j x y, V.mem i n → j = V.succ i → V.atPair f i x → V.atPair f j y → V.atPair L x y

theorem trails_exact : trails V V.omega T L z ↔ Paths V V.omega T L z := by
  constructor
  · rintro ⟨_,_,_,a,b,_,c,d⟩
    exact ⟨_,_,_,a,b,c,d⟩
  rintro ⟨_,_,_,a,b,rfl,d⟩
  exact ⟨_,_,_,a,b,V.laws.infinity.1.2 _ b,rfl,d⟩

theorem ciTrails (o T L z : Nat) :
    codesIn (fun V _ r => trails V (r o) (r T) (r L) (r z)) := by
  apply ciChange (ciSome (ciSome (ciSome (ciAnd (ciOrdered (z+3) 2 1) (ciAnd (ciMem 2 (o+3)) (ciAnd (ciMem 0
      (o+3)) (ciAnd (ciSucc 2 0) (ciAnd (ciMap 1 0 (T+3)) (ciAll (ciAll (ciAll (ciAll (ciImp (ciMem 3
      6) (ciImp (ciSucc 3 2) (ciImp (ciEntry 5 3 1) (ciImp (ciEntry 5 2 0) (ciEntry (L+7) 1
      0)))))))))))))))))
  intro V H h r k
  constructor
  · rintro ⟨_,_,_,d,_,_,a,b,c,e,g,w⟩
    refine ⟨_,_,_,a,b,c,e,g,?_⟩
    intro i j x y m n l u
    obtain ⟨p,q⟩ := entry_inside h d l
    obtain ⟨s,t⟩ := entry_inside h d u
    exact w _ p _ s _ q _ t m n l u
  rintro ⟨_,_,_,a,b,c,d,g,w⟩
  obtain ⟨i,j⟩ := Fragment.components h ((congrArg (fun x => V.mem x H) a).mp (k z))
  exact ⟨_,i,_,j,_,h _ (k o) _ c,a,b,c,d,g,fun u _ v _ x _ y _ => w u v x y⟩

end IU13B2.Dyadic.InternalTree.Loom
