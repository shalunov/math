import HiddenLC.Ordinary
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace HiddenLC
open CohenWords
open FirstJump.Prescribed (OneGeneric)
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

open Letter
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
variable {Tst : ℕ → ℕ → Prop} {i w n j : ℕ}

open Encodable
variable {a b c d e h : ℕ → ℕ} {k m r : ℕ}


variable {J : ℕ → ℕ → Prop} {e n u : ℕ}

def HitIn (A : Tape) (J : ℕ → ℕ → Prop) (e n u : ℕ) (P r : Tape) :=
  ∃ G, Fits G u ∧ Level J (fun Y => MatchRow (program (A ⊔ₜ P) e Y) (data r)) G n

theorem hitIn_open (A : Tape) (J : ℕ → ℕ → Prop) (e n u : ℕ) :
    IsOpen {x : Tape × Tape | HitIn A J e n u x.1 x.2} := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨P,r⟩ ⟨G,b,d,j,c,x,h,t⟩
  let k := key n d j
  let S := {P | Named (program (A ⊔ₜ P) e G) x (lock k)}
  let V := {r | addr (depth k) r = addr (depth k) (paint k x)}
  have o : IsOpen S := by
    have a : IsOpen {X | Named (run e (data X)) x (lock k)} :=
      (((given_right A).fixed e).named (.const _) (.const _)).topology 0
    exact a.preimage (join_continuous.comp
      ((join_continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))
  have p : IsOpen V := by unfold V;rw [bin_cyl];exact rawCylinder_open _
  refine ⟨S ×ˢ V,?_,o.prod p,h,(addr_eq _ _ _).mpr (fun i a => tape_eq (t i a))⟩
  exact fun _ y => ⟨G,b,d,j,c,x,y.1,fun i a => congrArg Bool.toNat ((addr_eq _ _ _).mp y.2 i a)⟩

theorem missed_closed (A : Tape) (J : ℕ → ℕ → Prop) (e n u : ℕ) :
    IsClosed {P | ∃ r, ¬HitIn A J e n u P r} := by
  let C := {x : Tape × Tape | HitIn A J e n u x.1 x.2}ᶜ
  have h : {P | ∃ r, ¬HitIn A J e n u P r} = Prod.fst '' C := by
    ext P
    exact ⟨fun ⟨r,y⟩ => ⟨(P,r),y,rfl⟩,fun ⟨⟨_,r⟩,a,b⟩ => b ▸ (show ∃ x, ¬HitIn A J e n u _ x from ⟨r,a⟩)⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace C (hitIn_open A J e n u).isClosed_compl

def Excluded (A : Tape) (J : ℕ → ℕ → Prop) (e n u : ℕ) :=
  {P | Rich (A ⊔ₜ P) e u ∧ ∃ r, ¬HitIn A J e n u P r}

theorem excluded_borel (A : Tape) (J : ℕ → ℕ → Prop) (e n u : ℕ) :
    MeasurableSet (Excluded A J e n u) :=
  (rich_meas A e u).inter (missed_closed A J e n u).measurableSet

theorem excluded_null (p : Selected [L] A (Good e) J) (n u : ℕ) :
    fairHaar (Excluded A J e n u) = 0 := by
  have a : ∀ᵐ P ∂fairHaar, P ∉ Excluded A J e n u := by
    filter_upwards [conull p n u] with P h
    rintro ⟨b,r,f⟩
    apply h
    refine ⟨b,fun w j z s => ?_⟩
    let k := key n (Nat.pair w u) j
    obtain ⟨x,i,q⟩ := bit_cover r (depth k)
    obtain ⟨g,v,y,l,d⟩ := s x i
    simp only [key,Nat.unpair_pair] at v
    exact f ⟨g,v,_,j,z,y,l,fun i a => (congrArg Bool.toNat (q i a).symm).trans (d i a)⟩
  simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp a


end HiddenLC
