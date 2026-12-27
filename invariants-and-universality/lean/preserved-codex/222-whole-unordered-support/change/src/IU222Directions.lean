import IU222Expansion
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


def Nonzero (d : N M) (s : Real M) := ∃ i, i < d ∧ bit s i = 1
def elementary (p q : N M) (s : Real M) :=
  if bit s q = 1 then toggleBit p s else s

theorem elemD {p q : Γ → N M} {s : Γ → Real M}
    (h : Num A p) (l : Num A q) (v : RV A s) :
    RV A (fun t => elementary (p t) (q t) (s t)) := by
  unfold elementary RV
  simp only [apply_ite Real.v]
  exact V.ite ((bitD v l).eq (Num.const _)) (toggleD h v).v v.v

theorem elem_bit (z : p ≠ q) (s : Real M) (i : N M) :
    bit (elementary p q s) i = modTwo p q (bit s) i := by
  by_cases e : i = p
  · rw [modTwo,ite_eq_left ⟨e,z⟩,elementary]
    rcases bit_cases s q with h|h
    · rw [ite_eq_right (by rw [h]; exact Ne.symm nz),h,bxc _ 0]
      exact ((show bx (0 : N M) _ = _ from ite_eq_left rfl).trans (bit_bool _ _)).symm
    rw [ite_eq_left h,toggled,ite_eq_left e,h]
  rw [modTwo,ite_eq_right (fun g => e g.1)]
  unfold elementary
  split
  · rw [toggled,ite_eq_right e]
  rfl

theorem toggle_twice (i : N M) (s : Real M) :
    toggleBit i (toggleBit i s) = s := by
  apply Real.by_bit; intro j
  by_cases e : j = i
  · rw [toggled,toggled,ite_eq_left e,ite_eq_left e]
    rcases bit_cases s j with h|h <;> simp [h,bx,IU823FO.bool,nz]
  simp only [toggled,ite_eq_right e]

theorem toggle_comm (i j : N M) (s : Real M) :
    toggleBit i (toggleBit j s) = toggleBit j (toggleBit i s) := by
  apply Real.by_bit; intro k
  simp only [toggled]
  split <;> split <;> rfl

structure Symmetric (d : N M) (R : Real M → Real M → Prop) : Prop where
  coded : BinaryD M R
  refl : ∀ {s t}, Agree s t d → R s t
  swap : ∀ {s t}, R s t → R t s
  chain : ∀ {s t u}, R s t → R t u → R s u
  moves : ∀ {p q s t}, p < d → q < d → p ≠ q → R s t →
    R (elementary p q s) (elementary p q t)

theorem toggled_edge (a : Symmetric d R) (e : R s t)
    (y : bit s q = 1) (z : bit t q = 0)
    (h : p < d) (l : q < d) (k : p ≠ q) : R s (toggleBit p s) := by
  have g := a.moves h l k e
  rw [elementary,ite_eq_left y,elementary,ite_eq_right (by rw [z]; exact Ne.symm nz)] at g
  exact a.chain e (a.swap g)

end Directions
end IU222FO.Decode
