import RelayLensFull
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


def beamArgs {α : Type} (z π i A C R Z k D : α) : Fin 24 → α :=
  fun j => (push z (push π (push i (push A (push C (push R
    (push Z (push k (fun _ => D)))))))) j.val)

def universalBeam (V : ZFCModel.{0}) (U P L π i A C R Z k D : V.obj) :=
  ∀ q, V.mem q P → everyReading V U P L q V.omega
    (beamArgs V.empty π i A C R Z k D) benchStatement

theorem beamEval (M : Presentation O) (g : Generic O G)
    (t : let e := checkInclusion M g
      let E := extension M g
      ∀ W, HighEnough E W → E.mem (e.j D) W →
        readBench E W E.omega E.empty (e.j i) (e.j A) (e.j C₀) (e.j R) (e.j Z)
          (e.j k) (filterObj M g) (e.j D)) :
    evaluated M g benchStatement (readWindow (beamArgs V.empty π i A C₀ R Z k D)) := by
  let e := checkInclusion M g
  let s := beamArgs V.empty π i A C₀ R Z k D
  have b : finiteSlots (readWindow s) := by
    refine ⟨List.ofFn s,fun j => List.mem_ofFn.mpr ?_⟩
    unfold readWindow
    split <;> exact ⟨_,rfl⟩
  apply bench_full (((b.map e.j).prepend (extension M g).omega).prepend (filterObj M g)) rfl
  · exact e.zero
  exact t

end IU13B2.Dyadic.InternalTree.Loom
