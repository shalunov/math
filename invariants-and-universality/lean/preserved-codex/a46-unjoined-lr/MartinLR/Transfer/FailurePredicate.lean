import MartinLR.Transfer.Processed
import MartinLR.Transfer.Descent
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {P : N M → Prop} (y : C.o=IU823FO.bit Y)

include y
theorem failsD (D T : Real M) (k : N M) : LocalPred M (Fails J O D T k) := by
  intro Γ A V c
  let a := (FnV.fixed (menuPC J O y (kon k) ident (kon 0)).1).call c
  have w := a.hi.look ((Num.const 0).cp (cylD (RV.const D) a.lo))
  have p : Family A (fun z => Cut.mask C.K (cutOf (V z))) :=
    Cut.belowD (RV.const _) c.lo.up (Num.norm (IU823FO.V.last A)).lo
  apply (w.hi.hi.lo.lt (Codes.valueD p w (RV.const T))).congr
  intro z
  change Codes.threshold (Reports.menu (menu J O k (V z) 0) 0 D) <
    Codes.value (Cut.mask C.K (cutOf (V z))) (Reports.menu (menu J O k (V z) 0) 0 D) T ↔ _
  rw [read J O y]
  have g : Measured (fun a => pow (Walk.exponent (V z))*valAt J O k (V z) D a) :=
    fun a => timesD (Num.const _) (valMeasured J O k _ D a)
  have h : Window (coins J O k).width (fun a => pow (Walk.exponent (V z))*valAt J O k (V z) D a) :=
    fun _ _ b => congrArg (fun t => pow (Walk.exponent (V z))*t) (valWindow J O k _ D _ _ b)
  rw [Codes.raw_score g h,Codes.rescale _ (Cut.maskD _ _) (valMeasured J O k _ D)]
  simp only [Codes.threshold,Codes.raw,lo_cp,hi_cp,Fails]

omit y in
def BadID (P : N M → Prop) (D T : Real M) (k i : N M) :=
  ∃ c x t, lo x=i ∧ AtCall J k c x t ∧ Processed P t ∧ Fails J O D T k c

theorem badD (D T : Real M) (k : N M) (p : LocalPred M P) :
    LocalPred M (BadID J O P D T k) := by
  intro Γ A W i
  let c := Num.norm (IU823FO.V.last A)
  let x := Num.norm (IU823FO.V.last A.up)
  let t := Num.norm (IU823FO.V.last A.up.up)
  apply IU823FO.D.exN
  apply IU823FO.D.exN
  apply IU823FO.D.exN
  exact (x.up.lo.eq i.up.up.up).and ((callD J k c.up.up x.up t).and
    ((processedD p t).and (failsD J O y D T k c.up.up)))

theorem last_bad (p : LocalPred M P) (h : Fails J O D T k (J.board k).top) :
    ∃ i, BadID J O P D T k i ∧ ∀ j, i<j → ¬BadID J O P D T k j := by
  have d : LocalPred M (BadID J O P D T k) := badD J O y D T k p
  have b : Bounded (BadID J O P D T k) := by
    refine ⟨lo (J.states (S k)),?_⟩
    rintro _ ⟨_,_,_,rfl,u,_⟩
    exact (call_bound J u).2
  obtain ⟨i,q,z⟩ := maximum (p:=BadID J O P D T k) (f:=fun x => x) d b
    (graph_exists (Num.norm (IU823FO.V.root M))) ⟨_,_,_,_,rfl,root_call J k,base_processed P,h⟩
  exact ⟨i,q,fun j g v => nlt (z j v) g⟩

end Visits
end MartinLR.Transfer
