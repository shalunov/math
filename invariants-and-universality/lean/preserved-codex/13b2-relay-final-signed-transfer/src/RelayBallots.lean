import RelayRealized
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

open BinaryNames (Below)
theorem ciBelow (P p q : Nat) :
    codesIn (fun V _ r => Below V (r P) (r p) (r q)) :=
  ciAnd (ciMem p P) (ciAnd (ciMem q P) (ciSub q p))

theorem ciBallot (T p x y : Nat) :
    codesIn (fun V _ r => BinaryNames.Row V (r T) (r p) (r x) (r y)) := by
  apply ciChange (ciSome (ciAnd (ciEntry (T+1) (p+1) 0) (ciOrdered 0 (x+1) (y+1))))
  intro V H h r i
  constructor
  · rintro ⟨z,_,a,d⟩
    change z = V.ordered (r x) (r y) at d
    subst z
    exact a
  intro m
  exact ⟨_,(entry_inside h (i T) m).2,m,rfl⟩

theorem ciVote (P T p x y : Nat) :
    codesIn (fun V _ r => Vote V (r P) (r T) (r p) (r x) (r y)) := by
  apply ciChange (ciSome (ciSome (ciAnd (ciBelow (P+2) (p+2) 0) (ciAnd (ciEntry (y+2) 1 0) (ciBallot (T+2) (p+2)
      (x+2) 1)))))
  intro V H h r i
  constructor
  · exact fun ⟨_,_,_,_,g⟩ => ⟨_,_,g⟩
  rintro ⟨b,t,k,m,z⟩
  obtain ⟨d,e⟩ := entry_inside h (i y) m
  exact ⟨_,d,_,e,k,m,z⟩

theorem ciSeats (T p x y : Nat) :
    codesIn (fun V _ r => Seats V (r T) (r p) (r x) (r y)) :=
  ciBex x (ciBallot (T+1) (p+1) 0 (y+1))

theorem ciPossible (P p : Nat) {J : LocalProperty} (j : codesIn J) :
    codesIn (fun V H r => ∃ t, Below V (r P) t (r p) ∧ J V H (push t r)) := by
  apply ciChange (ciSome (ciAnd (ciBelow (P+1) 0 (p+1)) j))
  intro V H h r i
  exact ⟨fun ⟨_,_,m⟩ => ⟨_,m⟩,fun ⟨_,b,z⟩ => ⟨_,h _ (i P) _ b.1,b,z⟩⟩

theorem ciPaired (P T : Nat) :
    codesIn (fun V _ r => Paired V (r P) (r T)) := by
  apply ciChange (ciAll (ciAll (ciAll (ciImp (ciMem 2 (P+3)) (ciImp (ciBallot (T+3) 2 1 0) (ciAnd (ciAll (ciAll
      (ciImp (ciBelow (P+5) 1 4) (ciImp (ciMem 0 3) (ciSome (ciAnd (ciBelow (P+6) 0 2) (ciVote (P+6)
      (T+6) 0 1 3))))))) (ciAll (ciAll (ciAll (ciImp (ciBelow (P+6) 2 5) (ciImp (ciBelow (P+6) 2 0)
      (ciImp (ciEntry 3 1 0) (ciSome (ciAnd (ciBelow (P+7) 0 3) (ciSeats (T+7) 0 5
      2)))))))))))))))
  intro V H h r i
  constructor
  · intro l p x y m w
    obtain ⟨a,b⟩ := Fragment.components h (entry_inside h (i T) w).2
    obtain ⟨u,v⟩ := l _ (h _ (i P) _ m) _ a _ b m w
    constructor
    · intro q z j k
      obtain ⟨_,_,t⟩ := u _ (h _ (i P) _ j.1) _ (h _ a _ k) j k
      exact ⟨_,t⟩
    intro q z t s d e
    obtain ⟨f,g⟩ := entry_inside h b e
    obtain ⟨_,_,k⟩ := v _ (h _ (i P) _ s.1) _ f _ g s d e
    exact ⟨_,k⟩
  intro l p _ x _ y _ m w
  obtain ⟨u,v⟩ := l _ _ _ m w
  constructor
  · intro q _ z _ j k
    obtain ⟨_,t,g⟩ := u _ _ j k
    exact ⟨_,h _ (i P) _ t.1,t,g⟩
  intro q _ z _ t _ s d e
  obtain ⟨_,k,g⟩ := v _ _ _ s d e
  exact ⟨_,h _ (i P) _ k.1,k,g⟩

end IU13B2.Dyadic.InternalTree.Loom
