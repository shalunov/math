import RelayPatternTests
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

variable {r : GraphReader V} {s : Fin 24 → V.obj}

def maskWindow (s : Nat → V.obj) := putTest s (s 0) (s 0)

theorem agreesOn.parameter (a : agreesOn V machineQueries S U P L Q R (refArgs V r π z) (readWindow s))
    (i : Nat) (n : i < 24) (m : V.mem (maskWindow (refArgs V r π z) i) S) :
    maskWindow (readWindow s) i = maskWindow (refArgs V r π z) i := by
  let x := maskWindow (refArgs V r π z) i
  have u : Formula.eq 0 (i+7) ∈ machineQueries :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_range.mpr n,rfl⟩)
  exact ((a (fun _ => x) (fun _ => m) _ u).mpr rfl).symm

theorem agreesOn.query (a : agreesOn V machineQueries S U P L Q R (refArgs V r π z) (readWindow s))
    (t : V.isTrans U) (p : V.mem Q U) (q : V.mem R U)
    (w : ∀ n, V.mem (readWindow s n) U) (k : V.sub S U)
    {F : (V : ZFCModel.{0}) → (Nat → V.obj) → Prop}
    (j : codesIn (fun V _ r => F V r)) (l' : j.choose ∈ machineQueries)
    (u : Fin 5 → V.obj) (v : ∀ n, V.mem (u n) S) :
    F V (entryLine u Q R (readWindow s)) ↔ F V (entryLine u P L (refArgs V r π z)) := by
  have b := entryLine.valid (J := fun x => V.mem x U) (fun n => k _ (v n)) p q w
  exact ((j.choose_spec _ _ t _ b).symm.trans (a _ v _ l')).trans
    (finiteSlots.full j (probeSlots _ _ _ _ _ _))

end IU13B2.Dyadic.InternalTree.Loom
