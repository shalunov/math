import ShuttleSideWidth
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def beforeIndex (V : ZFCModel.{0}) (n f a u : V.obj) :=
  V.mem u n ∧ ∃ x, V.atPair f u x ∧ V.mem x a

def indexedSigns (V : ZFCModel.{0}) (n m f g a t : V.obj) :=
  (∀ u, beforeIndex V n f a u → testPoint V u t) ∧
  (∀ u, beforeIndex V m g a u → ¬ testPoint V u t)

theorem dTestPoint (V : ZFCModel.{0}) (i j : Nat) :
    V.D (fun s => testPoint V (s i) (s j)) := by
  have d : V.D (fun s => ∃ A L K b z r, z = V.ordered A L ∧ r = V.ordered K b ∧
      s i = V.ordered z r ∧ Lit V A L K (s j) b) := by
    repeat first | apply dLit | apply D.orderedEq | apply D.some | apply D.both
  have eq : (fun s : Nat → V.obj => testPoint V (s i) (s j)) =
      (fun s => ∃ A L K b z r, z = V.ordered A L ∧ r = V.ordered K b ∧
      s i = V.ordered z r ∧ Lit V A L K (s j) b) := by
    funext s
    apply propext
    constructor
    · rintro ⟨A,L,K,b,u,v⟩
      exact ⟨A,L,K,b,_,_,rfl,rfl,u,v⟩
    rintro ⟨A,L,K,b,_,_,rfl,rfl,u,v⟩
    exact ⟨A,L,K,b,u,v⟩
  exact eq.symm ▸ d

theorem small_before (u : V.Map f n V.omegaOne) (j : V.InjOn f n) (a₀ : V.mem a V.omegaOne) :
    ∃ N, V.sub N n ∧ Count V N ∧ ∀ x, V.mem x N ↔ beforeIndex V n f a x := by
  obtain ⟨N,d⟩ := V.cut n (push f (V.env a))
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem y (s 2)) (by int16410)
  change ∀ x, V.mem x N ↔ beforeIndex V n f a x at d
  have r : V.sub N n := fun _ c => ((d _).mp c).1
  have b (x) (l : V.mem x N) : V.mem (V.app f x) a := by
    obtain ⟨_,_,w,q⟩ := (d _).mp l
    rw [map_at u w]
    exact q
  obtain ⟨g,m,h⟩ := count_restrict u r b
  refine ⟨N,r,ZFCModel.trans (B := a) ⟨g,m,?_⟩ (below_one a₀),d⟩
  intro x y i k l
  rw [h _ i,h _ k] at l
  exact j _ _ (r _ i) (r _ k) l

end IU13B2.Dyadic.InternalTree.Loom
