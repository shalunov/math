import RelayPressWorld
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

open IU11121.Hull

def quantify : Nat → Formula → Formula
  | 0, φ => φ
  | n+1, φ => .all (quantify n φ)

def clausify (φ : Formula) := quantify (IU11121.Hull.width φ) φ

theorem quantify_intro (φ : Formula) (h : ∀ s, φ.holds V.mem s) (n : Nat) :
    ∀ s, (quantify n φ).holds V.mem s := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun _ _ => ih _

theorem finite_section (X : V.obj) (φ : Formula) (s t : Nat → V.obj)
    (h : IU11121.Hull.Agree (IU11121.Hull.width φ) s t) :
    Sat V X s φ ↔ Sat V X t φ := by
  induction φ generalizing s t with
  | eq i j | mem i j =>
    have u := h i (Nat.lt_succ_of_le (le_max_left i j))
    have v := h j (Nat.lt_succ_of_le (le_max_right i j))
    simp only [Sat,u,v]
  | bot => exact Iff.rfl
  | imp p q ih jh =>
    exact imp_congr (ih s t (fun i k => h _ (lt_of_lt_of_le k (le_max_left _ _))))
      (jh s t (fun i k => h _ (lt_of_lt_of_le k (le_max_right _ _))))
  | all p ih =>
    exact forall_congr' fun x => imp_congr_right fun _ => ih _ _ (IU11121.Hull.extend h x)

theorem quantify_open (X : V.obj) (φ : Formula) (s r : Nat → V.obj) (n : Nat)
    (h : Sat V X s (quantify n φ)) (k : ∀ i, V.mem (r i) X) :
    ∃ u, IU11121.Hull.Agree n u r ∧ (∀ i, u (i+n) = s i) ∧ Sat V X u φ := by
  induction n generalizing s with
  | zero => exact ⟨s,fun _ i => (Nat.not_lt_zero _ i).elim,fun _ => rfl,h⟩
  | succ n ih =>
    obtain ⟨u,e,t,l⟩ := ih _ (h (r n) (k n))
    refine ⟨u,?_,?_,l⟩
    · intro i a
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with b|rfl
      · exact e i b
      have v := t 0
      rw [Nat.zero_add] at v
      exact v
    intro i
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact t (i+1)

theorem clausify_open (X : V.obj) (φ : Formula) (s r : Nat → V.obj)
    (h : Sat V X s (clausify φ)) (k : ∀ i, V.mem (r i) X) : Sat V X r φ := by
  obtain ⟨u,e,_,p⟩ := quantify_open X φ s r _ h k
  exact (finite_section X φ u r e).mp p

end IU13B2.Dyadic.InternalTree.Loom
