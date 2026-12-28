import RelayRankCandidate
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

theorem restrict_sat (φ : Formula) (j : Nat) (r : Nat → Nat) (t s : Nat → V.obj)
    (b : ∀ x, V.mem x X ↔ V.mem x H ∧ V.mem x (t j)) (a : ∀ i, t (r i) = s i) :
    Sat V H t (scopeBy j r φ) ↔ Sat V X s φ := by
  induction φ generalizing j r t s with
  | eq _ _ | mem _ _ => simp only [scopeBy,Sat,a]
  | bot => exact Iff.rfl
  | imp p q h k => exact imp_congr (h _ _ _ _ b a) (k _ _ _ _ b a)
  | all p h =>
    have c (x : V.obj) : Sat V H (push x t)
        (scopeBy (j+1) (push 0 (fun i => r i + 1)) p) ↔ Sat V X (push x s) p := by
      apply h (j+1) _ (push x t) (push x s) b
      rintro (_|i)
      · rfl
      exact a i
    exact ⟨fun v x u => (c x).mp (v x ((b x).mp u).1 ((b x).mp u).2),
      fun v x m u => (c x).mpr (v x ((b x).mpr ⟨m,u⟩))⟩

def Honest (V : ZFCModel.{0}) (l : List Formula) (A : V.obj) :=
  ∀ φ ∈ l, ∀ s : Nat → V.obj, (∀ i, V.mem (s i) A) →
    (Sat V A s φ ↔ φ.holds V.mem s)

theorem restrict_honest (h : Hull V H B (l.map scopedFormula)) (t : V.isTrans H)
    (k : V.mem X B) (w : reflectsList V (l.flatMap universalParts) X)
    (a : ∀ x, V.mem x A ↔ V.mem x B ∧ V.mem x X) : Honest V l A := by
  intro φ i s d
  have f (n) := (a _).mp (d n)
  have e := h.agreement _ (List.mem_map.mpr ⟨φ,i,rfl⟩) (push X s) (by
    rintro (_|n); exact k; exact (f n).1)
  refine (restrict_sat φ 0 (fun n => n+1) (push X s) s a (fun _ => rfl)).symm.trans
    (e.trans ((scoped_sat (t _ (h.inside _ k)) s φ).trans
      (w.agree φ ?_ s (fun n => (f n).2))))
  exact fun ψ j => List.mem_flatMap.mpr ⟨_,i,j⟩

end IU13B2.Dyadic.InternalTree.Loom
