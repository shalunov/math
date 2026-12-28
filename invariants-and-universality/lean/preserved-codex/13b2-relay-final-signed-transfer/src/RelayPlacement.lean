import RelaySegment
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

def placement (V : ZFCModel.{0}) (H : V.obj) :=
  ∀ a, V.mem a H → ∀ t, V.mem t H → ∀ e, V.mem e H →
    (∀ i, V.mem i a → ∃ y, Place V H t e i y) →
    ∃ r, V.mem r H ∧ ∃ f, V.mem f H ∧ V.Map f a r ∧
      ∀ i, V.mem i a → ∀ y, V.mem y r → V.atPair f i y → Place V H t e i y

theorem ciPlacement : portableLaw (fun V H _ _ => placement V H) :=
  ciAll (ciAll (ciAll (ciImp (ciBall 2 (ciExistsPlace 2 1 0))
    (ciSome (ciSome (ciAnd (ciMap 0 4 1) (ciBall 4 (ciBall 2
      (ciImp (ciEntry 2 1 0) (ciPlace 5 4 1 0))))))))))

theorem ambient_placement (h : SetAlgebra V H) (p : allSubsets V H) (k : holdsImages V H) :
    placement V H := by
  intro a m t _ e _ u
  obtain ⟨_,s⟩ := V.relate a H (push H (push t (V.env e)))
    (fun r => Place V (r 2) (r 3) (r 4) (r 0) (r 1)) (dPlace V 5 6 7 0 1)
  change V.Rel a H _ (Place V H t e) at s
  obtain ⟨f,j,l⟩ := select s (by
    intro i w
    obtain ⟨y,b⟩ := u _ w
    exact ⟨y,InternalTree.local_value h.trans b,b⟩)
  have b := fun i n => (j.2 i n).1
  obtain ⟨r,d,w⟩ := k _ _ _ m j b
  refine ⟨_,d,f,holds_maps h p k m j b,⟨j.1,fun _ n => ⟨w _ n,(j.2 _ n).2⟩⟩,?_⟩
  intro i n y _ z
  rw [←map_at j z]
  exact l _ n

def sections (V : ZFCModel.{0}) (H : V.obj) :=
  (∀ t, V.mem t H → ∀ e, V.mem e H → ∀ f, V.mem f H → ∀ x, V.mem x t →
    ∃ y, V.mem y H ∧ Section V t e f x y) ∧
  (∀ t, V.mem t H → ∀ e, V.mem e H → ∃ a, V.mem a H ∧ Available V H t e a)

theorem ciSections : portableLaw (fun V H _ _ => sections V H) :=
  ciAnd (ciAll (ciAll (ciAll (ciBall 2 (ciSome (ciSection 4 3 2 1 0))))))
    (ciAll (ciAll (ciSome (ciAvailable 2 1 0))))

theorem ambient_sections (h : SetAlgebra V H) (p : allSubsets V H) : sections V H := by
  constructor
  · intro t _ e _ f m x _
    obtain ⟨y,d⟩ := V.cut (V.sUnion (V.sUnion f)) (push t (push e (push f (V.env x))))
      (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) (s 4) i ∧ V.atPair (s 3) i (s 0))
      (by int16410)
    refine ⟨_,p _ (h.join (h.join m)) _ (fun _ i => ((d _).mp i).1),?_⟩
    intro j
    rw [d]
    refine ⟨And.right,fun n => ⟨?_,n⟩⟩
    obtain ⟨i,_,_,a⟩ := n
    exact second_component a
  intro t m e _
  obtain ⟨a,d⟩ := available V H t e
  exact ⟨a,p _ m _ (fun _ n => ((d _).mp n).1),d⟩

end IU13B2.Dyadic.InternalTree.Loom
