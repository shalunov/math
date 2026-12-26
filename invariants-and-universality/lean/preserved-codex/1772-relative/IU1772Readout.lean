import IU1772Display
/-! Truth in the actual extension, forcing at some member of the supplied filter, and satisfaction by represented regular-open names. There is no assertion that a condition forces the display. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


variable {N N' : ZFSet.{u}} (U : Space N) (W : Space N')
def displayCode := (Test.Display U (arg N 0) (arg N 1) (arg N 2)).code

set_option maxHeartbeats 12500000 in
theorem display_code : displayCode U = displayCode W := rfl

include W in
theorem display_spec {v : Nat → ZFSet.{u}} (hv : Params N' v) :
    Holds N' v (displayCode U) ↔ Display N' (v 0) (v 1) (v 2) := by
  rw [display_code U W]
  exact (Test.Display W (arg N' 0) (arg N' 1) (arg N' 2)).sound v hv

variable {P} {G : Set P.Conditions} (B : GroundZF M) (hG : Generic P G)
include hG

theorem forced_minimum (k : Kind) (r t : Code P) :
    Minimum (extension P G) k (r.get G) (t.get G) ↔
      ∃ p ∈ G, Force P p (Code.args r t) (minCode (ground_space P B) k) := by
  have hw := Code.args_names r t
  have hv : Params (extension P G) (fun i => val P G (Code.args r t i)) :=
    fun i => (mem_extension P G _).mpr ⟨_,(hw i).1,(hw i).2,rfl⟩
  exact (min_spec _ (generic_space B hG) k hv).symm.trans (forcing_truth B hG _ hw)

def triple (d v j : Code P) : Nat → ZFSet.{u} := push d.raw (Code.args v j)

theorem forced_display (d v j : Code P) :
    Display (extension P G) (d.get G) (v.get G) (j.get G) ↔
      ∃ p ∈ G, Force P p (triple d v j) (displayCode (ground_space P B)) := by
  have hw : Names P (triple d v j) := (Code.args_names v j).more d.inside d.hereditary
  have hv : Params (extension P G) (fun i => val P G (triple d v j i)) :=
    fun i => (mem_extension P G _).mpr ⟨_,(hw i).1,(hw i).2,rfl⟩
  exact (display_spec _ (generic_space B hG) hv).symm.trans (forcing_truth B hG _ hw)

omit hG
variable {Q : Type u} [Preorder Q] {S : Stage Q} {H : Set S.forcing.Conditions}
    (hH : Generic S.forcing H) (hM : ModelsGround S.M)

def Local (x : Nat → Stage.Domain hH) : Sentence → Prop
  | .eq i j => Stage.equal hH (x i) (x j)
  | .mem i j => Stage.member hH (x i) (x j)
  | .conj a b => Local x a ∧ Local x b
  | .neg a => ¬ Local x a
  | .ex a => ∃ t : Stage.Domain hH, Local (push t x) a

include hM in
theorem local_truth (x : Nat → Stage.Domain hH) (a : Sentence) :
    Local hH x a ↔ Holds (extension S.forcing H) (fun i => Stage.read hH (x i)) a := by
  induction a generalizing x with
  | eq i j => exact Stage.read_eq hM hH _ _
  | mem i j => exact Stage.read_mem hM hH _ _
  | conj a b ha hb => exact and_congr (ha x) (hb x)
  | neg a ha => exact not_congr (ha x)
  | ex a ha =>
    rw [Local,Holds]
    have aux (t : Stage.Domain hH) : Local hH (push t x) a ↔
        Holds (extension S.forcing H) (push (Stage.read hH t) (fun i => Stage.read hH (x i))) a := by
      rw [ha]
      have e : (fun i => Stage.read hH (push t x i)) =
          push (Stage.read hH t) (fun i => Stage.read hH (x i)) := by
        funext i; cases i <;> rfl
      rw [e]
    constructor
    · rintro ⟨t,h⟩
      exact ⟨_,Stage.read_in hH t,(aux t).mp h⟩
    · rintro ⟨z,hz,e⟩
      obtain ⟨t,rfl⟩ := Stage.read_surj hM hH hz
      exact ⟨t,(aux t).mpr e⟩

end MixedBV.Ground.Relative
end
