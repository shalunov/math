import RelayThreadCollect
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

theorem count_parts (a : Count V A) :
    ∃ B, Count V B ∧ ∀ x y, V.mem (V.ordered x y) A → V.mem x B ∧ V.mem y B := by
  obtain ⟨X,c,u⟩ := count_collect
    (R := fun _ t x => ∃ y, t = V.ordered x y) (by intro ι i j; int16410) (V.env A) a
  obtain ⟨Y,d,v⟩ := count_collect
    (R := fun _ t y => ∃ x, t = V.ordered x y) (by intro ι i j; int16410) (V.env A) a
  obtain ⟨B,h,k⟩ := count_union c d
  refine ⟨_,h,?_⟩
  intro x y b
  obtain ⟨_,l,_,e⟩ := u _ b ⟨_,_,rfl⟩
  obtain ⟨_,m,_,g⟩ := v _ b ⟨_,_,rfl⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) g
  exact ⟨(k _).mpr (.inl l),(k _).mpr (.inr m)⟩

theorem count_slots (c : Count V A) (u : V.Product A A X) (P L f U : V.obj) :
    ∃ Y, Count V Y ∧ ∀ a p R, V.mem a A → V.mem p A → Cut V P (V.succ a) R →
      ∃ S, V.mem S Y ∧ V.Rel U U S (oldSlot V A f R L a p) := by
  let rel : GroundRelation V := fun s t S => ∃ a p j R, t = V.ordered a p ∧ j = V.succ a ∧
    Cut V (s 0) j R ∧ V.Rel (s 3) (s 3) S (oldSlot V (s 4) (s 2) R (s 1) a p)
  have d : InternallyCodedRelation V rel := by
    intro ι i j
    unfold rel Cut early support ZFCModel.Rel oldSlot Bank13B2.Prefix
    repeat first | apply D.succEq | apply D.atPair | apply D.orderedEq | apply D.atom |
      apply D.both | apply D.imp | apply D.every | apply D.some | apply D.iff
  let e := push P (push L (push f (push U (V.env A))))
  obtain ⟨_,b,l⟩ := count_collect d e (StemCode.count_product u c c)
  refine ⟨_,b,?_⟩
  intro a p R m n z
  obtain ⟨_,q⟩ := old_slots V A U f R L a p
  obtain ⟨_,s,_,_,_,R',i,rfl,w,r⟩ := l _ ((product_entry u _ _).mpr ⟨m,n⟩)
    ⟨_,_,_,_,_,rfl,rfl,z,q⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) i
  have eq : R' = R := V.laws.ext _ _ fun p => (w p).trans (z p).symm
  subst R'
  exact ⟨_,s,r⟩

end IU13B2.Dyadic.InternalTree.Loom
