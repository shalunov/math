import Predecessor.ModelEndpoint
import Predecessor.ModelClopen

/-! Internal output names and uniform avoidance. Readout need not be
correct off the domain of a partial program. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

open RR.Internal.Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Internal.Shifted (hundred two)
open FirstJump.Internal.Estimates (compact_union)
variable {P T : Real M → Prop} {m n a b t : N M}


def forward (A G : Real M) (i : N M) (x : Real M) :=
  Program.readout (input A G x) i

theorem forwardD {x : Γ → Real M} (A G : Real M) (i : N M) (r : RV C x) :
    RV C (fun t => forward A G i (x t)) :=
  Program.readoutD (((RV.const A).join (RV.const G)).join r) (Num.const i)

theorem failure_outputs (p : failure A G e R) :
    Fails A G R (lo e) (lo (hi e)) (hi (hi e))
      (forward A G (lo e) R) (forward A G (lo (hi e)) R) := by
  obtain ⟨v,z,h⟩ := p
  unfold forward
  rw [Program.readout_exact h.1,Program.readout_exact h.2.1]
  exact h

def EventD (Q : N M → Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {C : Ctx M Γ} {I : Γ → N M} {v z : Γ → Real M},
    Num C I → RV C v → RV C z → D C (fun t => Q (I t) (v t) (z t))

def along (A G : Real M) (e : N M) (Q : N M → Real M → Real M → Prop)
    (i : N M) (x : Real M) :=
  Q i (forward A G (lo e) x) (forward A G (lo (hi e)) x)

variable {Q : N M → Real M → Real M → Prop}

theorem alongD (A G : Real M) (e : N M) (d : EventD Q) : ChoiceDef M (along A G e Q) :=
  fun i r => d i (forwardD A G _ r) (forwardD A G _ r)

theorem uniform_tail (ad : AD M) {F : N M → Real M → Prop}
    (d : Region M P) (p : NearFull P w) (f : ChoiceDef M F)
    (e : ∀ x, P x → ∃ i, ∀ j, i ≤ j → F j x) :
    ∃ i, NearFull (fun x => P x ∧ ∀ j, i ≤ j → F j x) w := by
  apply uniform_stage (F:=fun i x => ∀ j, i ≤ j → F j x) ad d p _ _ e
  · intro Γ C I X i x
    apply D.allN
    let j := Num.norm (V.last C)
    exact (i.up.le j).imp (f j x.up)
  exact fun l _ u j t => u _ (ll l t)

theorem large_random (p : NearFull P w) (d : Region M T) (t : Large w T) (B : Real M) :
    ∃ x, P x ∧ T x ∧ MartinLof B x := by
  apply byContradiction
  intro n
  exact large_not_thin p d t ((random_ae B _).sub fun x h r => n ⟨x,h.1,h.2,r⟩)

/-- A common tail works against *any* large clopen piece chosen later.
Even the oracle for sample randomness can be specified after the piece. -/
theorem avoidance_window (ad : AD M) (p : NearFull (failure A G e) w) (d : EventD Q)
    (ev : ∀ v z, MartinLof (join A v) z → ∃ i, ∀ j, i ≤ j → ¬ Q j v z) :
    ∃ i, ∀ j, i ≤ j → ∀ T, Region M T → Large w T → ∀ B, ∃ x v z,
      T x ∧ MartinLof B x ∧ Fails A G x (lo e) (lo (hi e)) (hi (hi e)) v z ∧ ¬ Q j v z := by
  have f : ChoiceDef M (fun i x => ¬along A G e Q i x) :=
    fun i x => (alongD A G e d i x).neg
  obtain ⟨i,s⟩ := uniform_tail ad (fun x => failureD A G (Num.const e) x) p f
    (fun _ h => ev _ _ (failure_outputs h).2.2.2.1)
  refine ⟨i,?_⟩
  intro j l T t r B
  obtain ⟨x,⟨h,c⟩,a,b⟩ := large_random s t r B
  exact ⟨x,_,_,a,b,failure_outputs h,c j l⟩

end LeastPred.Internal
