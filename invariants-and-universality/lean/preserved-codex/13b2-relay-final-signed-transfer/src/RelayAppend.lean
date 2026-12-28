import RelayRank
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

def nextFamily (V : ZFCModel.{0}) (A x y : V.obj) :=
  ∀ z, V.mem z y ↔ ∃ a b, V.mem a x ∧ V.mem b A ∧
    ∀ i, V.mem i z ↔ V.mem i a ∨ i = b

theorem ambient_next (h : SetAlgebra V H) (p : allSubsets V H) (k : holdsImages V H)
    (m : V.mem A H) (i : V.mem x H) : ∃ y, V.mem y H ∧ nextFamily V A x y := by
  obtain ⟨B,j,g⟩ := h.product i m
  obtain ⟨_,l⟩ := V.relate B H (push A (V.env x))
    (fun r => ∃ a b, r 0 = V.ordered a b ∧ ∀ t, V.mem t (r 1) ↔ V.mem t a ∨ t = b)
    (by int16410)
  change V.Rel B H _ (fun u y => ∃ a b, u = V.ordered a b ∧
    ∀ t, V.mem t y ↔ V.mem t a ∨ t = b) at l
  obtain ⟨f,w,q⟩ := select l (by
    intro z n
    obtain ⟨a,b,u,v,rfl⟩ := (g _).mp n
    have c := h.trans _ m _ v
    exact ⟨V.adjoin a b,h.join (h.pair (h.trans _ i _ u) (h.pair c c)),a,b,rfl,V.adjoin_iff a b⟩)
  obtain ⟨C,c,z⟩ := k _ _ _ j w (fun _ n => (w.2 _ n).1)
  obtain ⟨Y,u⟩ := V.cut C (push B (V.env f))
    (fun r => ∃ b, V.mem b (r 1) ∧ V.atPair (r 2) b (r 0)) (by int16410)
  change ∀ y, V.mem y Y ↔ V.mem y C ∧ ∃ b, V.mem b B ∧ V.atPair f b y at u
  refine ⟨_,p _ c _ (fun _ n => ((u _).mp n).1),?_⟩
  intro t
  rw [u]
  constructor
  · rintro ⟨_,a,r,d⟩
    obtain ⟨_,_,b,v,rfl⟩ := (g _).mp r
    obtain ⟨_,_,e,y⟩ := q _ r
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    rw [←map_at w d]
    exact ⟨_,_,b,v,y⟩
  rintro ⟨a,b,r,d,v⟩
  have a' := (g _).mpr ⟨_,_,r,d,rfl⟩
  obtain ⟨_,_,e,y⟩ := q _ a'
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  have l' := V.laws.ext _ _ (fun n => (v n).trans (y n).symm)
  rw [l']
  exact ⟨z _ a',_,a',(w.2 _ a').2⟩

end IU13B2.Dyadic.InternalTree.Loom
