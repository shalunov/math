import YuJump

/-! Separate internal reading in arbitrary first-order ZF models.
No axiom of determinacy for the ambient Lean universe is postulated. -/
open IU823FO IU8111 IU8114
namespace RR.Internal
universe u
variable {M : Model.{u}}

def OnCone (P : Real M → Prop) := ∃ b, ∀ x, TLe b x → P x

def DegreeMap (F : Real M → M.obj) :=
  Field F ∧ (∀ x, ∃ y : Real M, F x = degree y) ∧
  ∀ x y, degree x = degree y → F x = F y

def Raises (F : Real M → M.obj) (x : Real M) :=
  ∃ y : Real M, F x = degree y ∧ TLe x y ∧ ¬ TLe y x

def RandomBelow (F : Real M → M.obj) (x : Real M) :=
  ∃ y r : Real M, F x = degree y ∧ TLe r y ∧ MartinLof x r

def DegreeCE (F : Real M → M.obj) (x : Real M) :=
  ∃ y : Real M, F x = degree y ∧ ∃ e : N M, ∀ i : N M,
    bit y i = 1 ↔ Halts x (cp e i)

def ADTheorem : Prop :=
  ∀ M : Model.{u}, AD M → DC M → ∀ F : Real M → M.obj,
    DegreeMap F → OnCone (Raises F) →
    OnCone (RandomBelow F) ∧
    (OnCone (DegreeCE F) → OnCone (fun x => F x = degree (jump x)))

end RR.Internal
