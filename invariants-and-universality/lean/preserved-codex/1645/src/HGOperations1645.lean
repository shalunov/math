import HGForm1645

/-! Transport the checked pairing-group operations to one fixed carrier
    and identify the exact commutation test. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.HG
open Cardinal IU1631 IU.Root.Ch17.JointGroups
open scoped DirectSum Classical commutatorElement
universe u
variable {a : Cardinal.{u}} {m : ℕ}

def identify (m : ℕ) (σ : GTBits a) : X a m ≃ PairingGroup (form m σ) where
  toFun x := ⟨x.1, x.2.1, x.2.2⟩
  invFun y := (y.left, y.right, y.center)
  left_inv _ := rfl
  right_inv _ := rfl

def unit : X a m := (0,0,0)
def inv (σ : GTBits a) (x : X a m) : X a m :=
  (identify m σ).symm (identify m σ x)⁻¹
def mul (σ : GTBits a) (x y : X a m) : X a m :=
  (identify m σ).symm (identify m σ x * identify m σ y)

def center : Set (X a m) := {x | x.1 = 0 ∧ x.2.1 = 0}
def basis (m : ℕ) (i : Color a) : Vec a m := DirectSum.of _ i (intCyclicOne m)
def row (m : ℕ) (i : Color a) : X a m := (basis m i,0,0)
def col (m : ℕ) (j : Color a) : X a m := (0,basis m j,0)

theorem inv_dep (x : X a m) :
    ∃ s : Finset (GTKey a), ∀ σ τ, (∀ i ∈ s, σ i = τ i) → inv σ x = inv τ x := by
  obtain ⟨s,hs⟩ := local_form x.1 x.2.1
  exact ⟨s, fun σ τ h => congrArg (fun z => (-x.1,-x.2.1,-x.2.2 + z)) (hs σ τ h)⟩

theorem mul_dep (x y : X a m) :
    ∃ s : Finset (GTKey a), ∀ σ τ, (∀ i ∈ s, σ i = τ i) → mul σ x y = mul τ x y := by
  obtain ⟨s,hs⟩ := local_form x.1 y.2.1
  exact ⟨s, fun σ τ h =>
    congrArg (fun z => (x.1 + y.1,x.2.1 + y.2.1,x.2.2 + y.2.2 + z)) (hs σ τ h)⟩

variable (σ : GTBits a)

theorem assoc (x y z : X a m) : mul σ (mul σ x y) z = mul σ x (mul σ y z) :=
  congrArg (identify m σ).symm (mul_assoc (identify m σ x) (identify m σ y) (identify m σ z))
theorem left (x : X a m) : mul σ unit x = x :=
  congrArg (identify m σ).symm (one_mul (identify m σ x))
theorem right (x : X a m) : mul σ x unit = x :=
  congrArg (identify m σ).symm (mul_one (identify m σ x))
theorem inverse (x : X a m) : mul σ (inv σ x) x = unit :=
  congrArg (identify m σ).symm (inv_mul_cancel (identify m σ x))

theorem closed (x y : X a m) (hx : x ∈ center) (hy : y ∈ center) : mul σ x y ∈ center := by
  change x.1 + y.1 = 0 ∧ x.2.1 + y.2.1 = 0
  rw [hx.1,hx.2,hy.1,hy.2,zero_add]
  exact ⟨rfl,rfl⟩

theorem comm (x y : X a m) :
    mul σ (mul σ (mul σ x y) (inv σ x)) (inv σ y) ∈ center := by
  change (identify m σ).symm ⁅identify m σ x, identify m σ y⁆ ∈ center
  rw [PairingGroup.commutator_coordinates]
  exact ⟨rfl,rfl⟩

theorem central (x y : X a m) (hx : x ∈ center) : mul σ x y = mul σ y x := by
  rcases x with ⟨l,r,c⟩
  change l = 0 ∧ r = 0 at hx
  obtain ⟨rfl,rfl⟩ := hx
  exact congrArg (identify m σ).symm
    (PairingGroup.center_commutes (identify m σ y) (Multiplicative.ofAdd c)).symm.eq

theorem pow_eq (x : X a m) (n : ℕ) :
    identify m σ (GTPow (mul σ) unit x n) = (identify m σ x)^n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [GTPow, pow_succ, ← ih]
    rfl

theorem test (hm : 2 ≤ m) (x : GTKey a) :
    mul σ (row m (x ⟨0⟩)) (col m (x ⟨1⟩)) =
      mul σ (col m (x ⟨1⟩)) (row m (x ⟨0⟩)) ↔ σ x = true := by
  let t := form m σ
  let R := PairingGroup.row t (Multiplicative.ofAdd (basis m (x ⟨0⟩)))
  let S := PairingGroup.col t (Multiplicative.ofAdd (basis m (x ⟨1⟩)))
  change (identify m σ).symm (R*S) = (identify m σ).symm (S*R) ↔ _
  rw [(identify m σ).symm.injective.eq_iff, ← commutatorElement_eq_one_iff_mul_comm]
  have h := PairingGroup.row_col_commutator (t := t) (basis m (x ⟨0⟩)) (basis m (x ⟨1⟩))
  change ⁅R,S⁆ = PairingGroup.centerEmbedding t
    (Multiplicative.ofAdd (form m σ (DirectSum.of _ (x ⟨0⟩) (intCyclicOne m))
      (DirectSum.of _ (x ⟨1⟩) (intCyclicOne m)))) at h
  rw [h, form_basis, ← map_one (PairingGroup.centerEmbedding t),
    PairingGroup.centerEmbedding_injective.eq_iff]
  exact mark_zero hm σ x

/-- A row and a column are distinct even before passing to the extension. -/
theorem apart (hm : 2 ≤ m) (i j : Color a) : row m i ≠ col m j := by
  intro he
  let f : GTBits a := fun _ => false
  have h := (test f hm (key i j)).mp (by simp [key,he])
  exact Bool.false_ne_true h

end IU1645.HG
end

#print axioms IU1645.HG.test
#print axioms IU1645.HG.comm
#print axioms IU1645.HG.pow_eq
