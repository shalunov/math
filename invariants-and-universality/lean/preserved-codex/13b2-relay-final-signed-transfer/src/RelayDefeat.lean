import RelayControls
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

theorem ciLocked (a B : Nat) : codesIn (fun V _ r => Fixed V (r a) (r B)) := by
  apply ciChange (ciBall B (ciCovered (a+1) 0))
  intro V H _ r _
  exact ⟨fun g s J q m => g q m s J,fun g q m s J => g s J q m⟩

theorem ciDefeat (o X Q a B s J L : Nat) :
    codesIn (fun V _ r => Defeat V (r o) (r X) (r Q) (r a) (r B) (r s) (r J) (r L)) := by
  apply ciAnd (ciBex Q (ciOrdered 0 (s+1) (J+1)))
  apply ciAnd (ciMap L J X)
  apply ciAnd
  · apply ciChange (ciBall J (ciAll (ciImp (ciEntry (a+2) 1 0) (ciEntry (L+2) 1 0))))
    intro V H h r i
    exact ⟨fun t x b y p => t _ b _ (entry_inside h (i a) p).2 p,fun t x b y _ => t x b y⟩
  apply ciChange (ciAll (ciAll (ciAll (ciImp (ciMem 0 (B+3)) (ciImp (ciOrdered 0 2 1) (ciNot (ciOr (ciCompare
      (o+3) (X+3) (a+3) (s+3) 1 2 1) (ciCompare (o+3) (X+3) (L+3) 2 (J+3) (s+3) (J+3)))))))))
  intro V H h r i
  constructor
  · intro u t K p m y
    have l := h _ (i B) _ m
    obtain ⟨w,z⟩ := ordered_inside h l y
    exact u _ w _ z _ l m y
  exact fun u t _ K _ p _ => u t K p

def relativeReject (V : ZFCModel.{0}) (H o X Q B a : V.obj) :=
  Fixed V a B ∧ ∃ s, V.mem s H ∧ ∃ J, V.mem J H ∧ ∃ L, V.mem L H ∧
    V.sub L a ∧ Defeat V o X Q a B s J L

theorem ciRelativeReject (o X Q B a : Nat) :
    codesIn (fun V H r => relativeReject V H (r o) (r X) (r Q) (r B) (r a)) :=
  (ciAnd (ciLocked a B) (ciSome (ciSome (ciSome (ciAnd (ciSub 0 (a+3)) (ciDefeat (o+3) (X+3)
      (Q+3) (a+3) (B+3) 2 1 0))))))

def trims (V : ZFCModel.{0}) (H : V.obj) :=
  ∀ a J, V.mem a H → V.mem J H →
    ∃ L, V.mem L H ∧ ∀ z, V.mem z L ↔ V.mem z a ∧ ∃ x, V.mem x J ∧ ∃ y, z = V.ordered x y

theorem ciTrim : codesIn (fun V _ r => ∃ x, V.mem x (r 1) ∧ ∃ y, r 0 = V.ordered x y) :=
  ciBex 1 (ciStemAt 0 1)

theorem reject_exact (h : V.isTrans H) (c : trims V H) (p : V.mem a H) (q : V.mem Q H) :
    relativeReject V H V.omega X Q B a ↔ Loom.Reject V V.omega X Q B a := by
  apply and_congr_right
  intro _
  constructor
  · exact fun ⟨_,_,_,_,_,_,t⟩ => ⟨_,_,_,t⟩
  rintro ⟨s,J,L,m,d⟩
  obtain ⟨_,u,e⟩ := d.1
  obtain ⟨w,j⟩ := ordered_inside h (h _ q _ u) e
  obtain ⟨R,k,y⟩ := c _ _ p j
  have eq : L = R := by
    apply V.laws.ext
    intro z
    rw [y]
    constructor
    · intro n
      obtain ⟨_,l,r⟩ := d.2.1.1 _ n
      exact ⟨m _ n,_,l,_,r⟩
    rintro ⟨i,x,l,_,rfl⟩
    exact d.2.2.1 x l _ i
  exact ⟨_,w,_,j,_,eq.symm ▸ k,m,d⟩

end IU13B2.Dyadic.InternalTree.Loom
