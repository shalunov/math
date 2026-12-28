import RelayImage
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

theorem ciSection (t e f x y : Nat) : codesIn (fun V _ r =>
    Section V (r t) (r e) (r f) (r x) (r y)) := by
  apply ciChange (ciAll (ciIff (ciMem 0 (y+1)) (ciBex (t+1)
    (ciAnd (ciEntry (e+2) (x+2) 0) (ciEntry (f+2) 0 1)))))
  intro V H h r m
  constructor
  · intro u j
    constructor
    · exact fun i => (u j (h _ (m y) _ i)).mp i
    rintro ⟨i,a,b,c⟩
    exact (u j (Fragment.components h (h _ (m f) _ c)).2).mpr ⟨_,a,b,c⟩
  exact fun u j _ => u j

theorem ciSegment (t e p : Nat) : codesIn (fun V _ r =>
    Segment V (r t) (r e) (r p)) := by
  apply ciChange (ciAll (ciAll (ciImp (ciMem 1 (t+2)) (ciImp (ciEntry (p+2) 1 0)
    (ciAnd (ciBall (t+2) (ciImp (ciEntry (e+3) 2 0) (ciHas (p+3) 0)))
      (ciSection (t+2) (e+2) (p+2) 1 0))))))
  intro V H h r m
  constructor
  · intro u x y i j
    obtain ⟨l,a⟩ := Fragment.components h (h _ (m p) _ j)
    exact u _ l _ a i j
  exact fun u x _ y _ => u x y

theorem ciPlace (t e x y : Nat) : codesIn (fun V H r =>
    Place V H (r t) (r e) (r x) (r y)) :=
  ciSome (ciAnd (ciSegment (t+1) (e+1) 0) (ciEntry 0 (x+1) (y+1)))

theorem ciExistsPlace (t e x : Nat) : codesIn (fun V H r =>
    ∃ y, Place V H (r t) (r e) (r x) y) := by
  apply ciChange (ciSome (ciPlace (t+1) (e+1) (x+1) 0))
  intro V H h r _
  exact ⟨fun ⟨_,_,l⟩ => ⟨_,l⟩,fun ⟨_,l⟩ => ⟨_,InternalTree.local_value h l,l⟩⟩

theorem ciAvailable (t e a : Nat) : codesIn (fun V H r =>
    Available V H (r t) (r e) (r a)) := by
  apply ciChange (ciAll (ciIff (ciMem 0 (a+1)) (ciAnd (ciMem 0 (t+1))
    (ciExistsPlace (t+1) (e+1) 0))))
  intro V H h r m
  constructor
  · intro u x
    exact ⟨fun i => (u _ (h _ (m a) _ i)).mp i,
      fun i => (u _ (h _ (m t) _ i.1)).mpr i⟩
  exact fun u x _ => u x

end IU13B2.Dyadic.InternalTree.Loom
