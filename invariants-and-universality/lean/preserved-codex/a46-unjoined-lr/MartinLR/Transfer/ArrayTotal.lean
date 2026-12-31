import MartinLR.Transfer.ArrayUnique
import RR.ModelColumns

/-! Totality in both directions, by model induction over the ordinally
sorted block. No choice of a representative at ambiguous endpoints is fixed. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

open RR.Internal.Consumer (splice splice_same splice_other)
variable {R O Y Z B : Real M} {U V : Γ → Real M}

def Through (h n : N M) (f : Fn M) (j : N M) (R B : Real M) :=
  ∀ k i, i<j → held h n f R B k i

theorem throughD (h n : N M) (d : Inside f) (r : RV A U) (y : RV A V) (j : Num A I) :
    D A (fun z => Through h n f (I z) (U z) (V z)) := by
  apply D.allN
  let k := Num.norm (IU823FO.V.last A)
  let i := Num.norm (IU823FO.V.last A.up)
  have u : FnV A.up.up (fun z => node h n f (V z.1.1) (asN M z.2)) :=
    (layerD h (pow n) d i.s).up.call
      ((timesD (packD (Num.const n) y.up.up i) (Num.const _)).up.add (Num.norm (IU823FO.V.last A.up.up)))
  let s := (Num.const n).add k.up
  exact D.allN ((i.lt j.up.up).imp (cellD (sigmaD (Num.const _) u)
    (flatRowD n k.up.up u.up (Num.norm (IU823FO.V.last A.up.up)))
    (rankD (laneD i r.up.up) s) (rankD (laneD i y.up.up) s)))

theorem row_iff (t : Regular h n f) (v : i<h) :
    (∀ k, held h n f R B k i) ↔ Integral (rowLaw t B v).law (lane i R) (lane i B) := by
  constructor
  · intro q s b
    obtain ⟨k,rfl⟩ := apart (show n≤s from b)
    exact (holds_iff t v).mp (q k) (leP _ _)
  exact fun q k => (holds_iff t v).mpr (fun a => q _ a)

theorem forward (t : Regular h n f) (R : Real M) : ∃ B, Exact h n f R B := by
  change ∃ B, Through h n f h R B
  apply D.ind (r:=fun j => j≤h → ∃ B, Through h n f j R B) _ _ _ h (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (D.exR (throughD _ _ t.defined
      (RV.const _) (RV.view (IU823FO.V.last (base M))) i.up))
  · exact fun _ => ⟨R,fun _ _ v => (lt0 _ v).elim⟩
  intro i e l
  have v := Sle.mp l
  obtain ⟨B,b⟩ := e (le_of_lt v)
  obtain ⟨Y,y⟩ := (rowLaw t B v).forward (lane i R)
  let Z := splice B Y i
  have s : Same i Z B := fun j w => splice_other _ _ (ne_of_lt w)
  refine ⟨Z,fun k j r => (row_iff t (tll r l)).mpr ?_ k⟩
  rcases ltS.mp r with rfl|w
  · rw [law_eq t _ (packed n s),show lane j Z=Y from splice_same _ _ _]
    exact y
  have m : Same j Z B := fun a q => s a (IU823FO.trans q w)
  rw [law_eq t _ (packed n m),s j w]
  exact (row_iff t _).mp (fun k => b _ _ w)

theorem inverse (t : Regular h n f) (B : Real M) : ∃ R, Exact h n f R B := by
  change ∃ R, Through h n f h R B
  apply D.ind (r:=fun j => j≤h → ∃ R, Through h n f j R B) _ _ _ h (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (D.exR (throughD _ _ t.defined
      (RV.view (IU823FO.V.last (base M))) (RV.const _) i.up))
  · exact fun _ => ⟨B,fun _ _ v => (lt0 _ v).elim⟩
  intro i e l
  have v := Sle.mp l
  obtain ⟨R,b⟩ := e (le_of_lt v)
  obtain ⟨Y,y⟩ := (rowLaw t B v).inverse (lane i B)
  refine ⟨splice R Y i,fun k j r => (row_iff t (tll r l)).mpr ?_ k⟩
  rcases ltS.mp r with rfl|w
  · rw [show lane j (splice R Y j)=Y from splice_same _ _ _]
    exact y
  rw [show lane j (splice R Y i)=lane j R from splice_other _ _ (ne_of_lt w)]
  exact (row_iff t _).mp (fun k => b _ _ w)

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
