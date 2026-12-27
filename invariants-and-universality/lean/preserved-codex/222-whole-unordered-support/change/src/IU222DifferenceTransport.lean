import IU222ComponentSlots
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


def displaced (b d j : N M) (r v : Real M) :=
  Cyl (addBits v (letters b d j r)) d

theorem displacedD (b d : N M) {r v : Γ → Real M} {j : Γ → N M}
    (l : Num A j) (h : RV A r) (e : RV A v) :
    Num A (fun t => displaced b d (j t) (r t) (v t)) :=
  cylD (addD e (lettersD (Num.const b) (Num.const d) l h)) (Num.const _)

theorem diff_eq : digitWord b d j s = displaced b d j r v ↔
    ∀ i, i < d → diffAt b d j i s r = bit v i := by
  have t (i) : bit (letters b d j s) i = bit (addBits v (letters b d j r)) i ↔
      diffAt b d j i s r = bit v i := by
    rw [letters_bit,add_bit,letters_bit,diffAt]
    rcases bit_cases v i with l|l <;> rcases bit_cases r (site b d j i) with u|u <;>
      rcases bit_cases s (site b d j i) with y|y <;>
      simp [l,u,y,bx,IU823FO.bool,nz,Ne.symm nz]
  exact ⟨fun h i l => (t i).mp (cyl_agree h i l),fun h =>
    cyl_eq (fun i l => (t i).mpr (h i l))⟩

def turn (p q : N M) (s : Real M) := if p = q then s else elementary p q s

theorem turn_bit (p q : N M) (s : Real M) (i : N M) :
    bit (turn p q s) i = modTwo p q (bit s) i := by
  by_cases h : p = q
  · rw [turn,ite_eq_left h,modTwo,ite_eq_right (fun e => e.2 h)]
  rw [turn,ite_eq_right h,elem_bit h]

def Motion (b d a : N M) (v w : Real M) :=
  PreservesBlocks b d a ∧
  ∀ r j, moveDigit a b d j (displaced b d j r v) r = displaced b d j (act a r) w

theorem shear_motion (h : p < d) (l : q < d) (b e : N M) (v : Real M) :
    Motion b d (commandAt b d p q e) v (turn p q v) := by
  let a := commandAt b d p q e
  have g : PreservesBlocks b d a := by
    intro i; rw [show act a = _ from act_shear h l b e]; exact shear_agree h l _ _ _
  refine ⟨g,fun r j => ?_⟩
  let s := candidate r b d j (displaced b d j r v)
  have m : Agree s r (baseAt b d j) := candidate_head _ _ _ _ _
  have z : digitWord b d j s = displaced b d j r v :=
    candidate_digit _ _ _ (show Level d (displaced b d j r v) from ⟨_,rfl⟩)
  have y := move_at (g j) (g (S j)) m
  rw [z] at y
  apply y.trans
  apply diff_eq.mpr
  intro i w
  rw [show act a = _ from act_shear h l b e,shear_difference h l m _ w,turn_bit]
  simp only [modTwo,diff_eq.mp z _ w,diff_eq.mp z _ l]

theorem edit_motion (b d m z : N M) (v : Real M) :
    Motion b d (commandAt m 0 0 0 z) v v := by
  refine ⟨fun j => by rw [act_prefix]; exact change_agree _ _ _,fun r j => ?_⟩
  unfold moveDigit
  rw [act_prefix]
  apply diff_eq.mpr
  intro i w
  unfold diffAt change; rw [← add_xor,← add_xor,xor_drop]
  exact diff_eq.mp (candidate_digit _ _ _
    (show Level d (displaced b d j r v) from ⟨_,rfl⟩)) i w

end Directions
end IU222FO.Decode
