module
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Nat.ModEq

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

/-- The usual coherent residues of a p-adic integer, with no operation
for inferring residues from group elements. -/
structure CoherentScalars (p : ℕ) where
  residue : ℕ → ℕ
  bounded : ∀ n, residue n < p^n
  reduces : ∀ m n, m ≤ n → residue n % p^m = residue m

variable {p : ℕ} {D : Type u} [AddCommGroup D]

def PrimaryGroup (p : ℕ) (D : Type u) [AddCommGroup D] : Prop :=
  ∀ x : D, ∃ n : ℕ, p^n • x = 0

theorem kills_at_later_depth {r n : ℕ} {x : D} (h : r ≤ n) (hx : p^r • x = 0) :
    p^n • x = 0 := by
  have ht : n = r + (n-r) := (Nat.add_sub_of_le h).symm
  rw [ht,pow_add,mul_nsmul,hx,nsmul_zero]

theorem CoherentScalars.same_action_of_le (a : CoherentScalars p)
    {r n : ℕ} {x : D} (h : r ≤ n) (hx : p^r • x = 0) :
    a.residue n • x = a.residue r • x := by
  have hw := Nat.mod_add_div (a.residue n) (p^r)
  rw [a.reduces r n h] at hw
  calc
    _ = (a.residue r + p^r * (a.residue n / p^r)) • x := congrArg (· • x) hw.symm
    _ = a.residue r • x := by
      rw [add_nsmul,mul_nsmul,hx,nsmul_zero,add_zero]

theorem CoherentScalars.same_action (a : CoherentScalars p)
    {r n : ℕ} {x : D} (hr : p^r • x = 0) (hn : p^n • x = 0) :
    a.residue r • x = a.residue n • x := by
  rcases le_total r n with h|h
  · exact (a.same_action_of_le h hr).symm
  · exact a.same_action_of_le h hn

def CoherentScalars.action (a : CoherentScalars p) (hD : PrimaryGroup p D) : D →+ D where
  toFun x := a.residue ((hD x).choose) • x
  map_zero' := nsmul_zero _
  map_add' x y := by
    let n := max (hD x).choose (hD y).choose
    have hx : p^n • x = 0 :=
      kills_at_later_depth (le_max_left _ _) (hD x).choose_spec
    have hy : p^n • y = 0 :=
      kills_at_later_depth (le_max_right _ _) (hD y).choose_spec
    have hz : p^n • (x + y) = 0 := by rw [nsmul_add,hx,hy,zero_add]
    change a.residue ((hD (x+y)).choose) • (x+y) =
      a.residue ((hD x).choose) • x + a.residue ((hD y).choose) • y
    rw [a.same_action (hD (x+y)).choose_spec hz,a.same_action (hD x).choose_spec hx,
      a.same_action (hD y).choose_spec hy,nsmul_add]

theorem CoherentScalars.action_eq (a : CoherentScalars p) (hD : PrimaryGroup p D)
    {x : D} {n : ℕ} (hx : p^n • x = 0) : a.action hD x = a.residue n • x :=
  a.same_action (hD x).choose_spec hx

#print axioms CoherentScalars.action_eq
end
end IU.Root.Ch17.JointGroups
