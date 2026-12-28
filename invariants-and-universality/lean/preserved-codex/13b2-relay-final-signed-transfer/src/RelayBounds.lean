import RelayLogic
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

theorem ciChange {J K : LocalProperty} (i : codesIn J)
    (a : ∀ V : ZFCModel.{0}, ∀ H, V.isTrans H → ∀ r : Nat → V.obj,
      (∀ n, V.mem (r n) H) → (J V H r ↔ K V H r)) : codesIn K := by
  obtain ⟨p,k⟩ := i
  exact ⟨p,fun V H h r m => (k V H h r m).trans (a V H h r m)⟩

theorem ciBall (t : Nat) {J : LocalProperty} (i : codesIn J) :
    codesIn (fun V H r => ∀ x, V.mem x (r t) → J V H (push x r)) := by
  apply ciChange (ciAll (ciImp (ciMem 0 (t+1)) i))
  intro V H h r m
  exact ⟨fun l x a => l x (h _ (m t) _ a) a,fun l x _ => l x⟩

theorem ciBex (t : Nat) {J : LocalProperty} (i : codesIn J) :
    codesIn (fun V H r => ∃ x, V.mem x (r t) ∧ J V H (push x r)) := by
  apply ciChange (ciSome (ciAnd (ciMem 0 (t+1)) i))
  intro V H h r m
  exact ⟨fun ⟨_,_,z⟩ => ⟨_,z⟩,fun ⟨_,a,j⟩ => ⟨_,h _ (m t) _ a,a,j⟩⟩

theorem ciGraph (x y p : Nat) :
    codesIn (fun V _ r => ∀ t, V.mem t (r p) →
      ∃ i j, V.mem i (r x) ∧ V.mem j (r y) ∧ t = V.ordered i j) := by
  apply ciChange (ciBall p (ciBex (x+1) (ciBex (y+2) (ciOrdered 2 1 0))))
  intro V H _ r _
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    ⟨fun ⟨a,m,b,n,z⟩ => ⟨a,b,m,n,z⟩,fun ⟨a,b,m,n,z⟩ => ⟨a,m,b,n,z⟩⟩

theorem ciFunctional (p : Nat) : codesIn (fun V _ r =>
    ∀ i j k, V.atPair (r p) i j → V.atPair (r p) i k → j = k) := by
  apply ciChange (ciAll (ciAll (ciAll (ciImp (ciEntry (p+3) 2 1)
    (ciImp (ciEntry (p+3) 2 0) (ciEq 1 0))))))
  intro V H h r m
  constructor
  · intro q i j k u v
    obtain ⟨a,b⟩ := Fragment.components h (h _ (m p) _ u)
    exact q _ a _ b _ (Fragment.components h (h _ (m p) _ v)).2 u v
  exact fun q i _ j _ k _ => q i j k

theorem ciHas (p x : Nat) : codesIn (fun V _ r => Has V (r p) (r x)) := by
  apply ciChange (ciSome (ciEntry (p+1) (x+1) 0))
  intro V H h r m
  exact ⟨fun ⟨a,_,i⟩ => ⟨a,i⟩,fun ⟨a,i⟩ =>
    ⟨a,(Fragment.components h (h _ (m p) _ i)).2,i⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
