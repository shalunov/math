module
public import JointGroupsSimultaneousExact
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.QuotientGroup

@[expose] public section
open scoped Cardinal DirectSum commutatorElement Classical
universe u v w
namespace IU.Root.Ch17.JointGroups
noncomputable section

def ExponentDivides (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ g : G, g ^ p = 1

def BoundedGroup.isPrimeTensor {b : Cardinal.{u}} (G : BoundedGroup b) (p : ℕ) : Prop :=
  letI := G.group
  ClassTwo G.verts ∧ ExponentDivides p G.verts ∧ Cardinal.mk (commutator G.verts) ≤ p

abbrev PrimeTensorCode (b : Cardinal.{u}) (p : ℕ) := {G : BoundedGroup b // G.isPrimeTensor p}

theorem intCyclic_card_of_pos {p : ℕ} (hp : 0 < p) :
    Cardinal.mk (IntCyclic p) = p := by
  let : NeZero p := ⟨hp.ne'⟩
  rw [Cardinal.mk_congr (Int.quotientZMultiplesNatEquivZMod p).toEquiv,Cardinal.mk_fintype,ZMod.card]

theorem intCyclic_nsmul (p : ℕ) (x : IntCyclic p) : p • x = 0 := by
  obtain ⟨k,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (p : ℤ)) x
  change p • (k : IntCyclic p) = 0
  rw [intCyclicCoe_as_zsmul,← natCast_zsmul,smul_comm,intCyclicOne_annihilated,smul_zero]

theorem primeAxes_nsmul {I : Type u} (p : ℕ) (x : ⨁ _ : I, IntCyclic p) : p • x = 0 := by
  ext i
  rw [DFinsupp.nsmul_apply,DFinsupp.zero_apply]
  exact intCyclic_nsmul p _

theorem prime_cyclic_coordinates {A : Type u} [AddCommGroup A] {p : ℕ} (hp : p.Prime)
    (h : ∀ x : A, p • x = 0) :
    ∃ I : Type u, Cardinal.mk I ≤ Cardinal.mk A ∧ Nonempty ((⨁ _ : I,IntCyclic p) ≃+ A) := by
  obtain ⟨I,K,⟨e⟩,hI,hK⟩ := prime_bounded_split hp 0 (fun x => by simpa using h x)
  have hK' (x : K) : x = 0 := by simpa using hK x
  refine ⟨I,hI,⟨?_⟩⟩
  have he : p ^ (0+1 : ℕ) = p := by simp
  have e' : (K × (⨁ _ : I, IntCyclic p)) ≃+ A :=
    (congrArg (fun k : ℕ => (K × (⨁ _ : I, IntCyclic k)) ≃+ A) he).mp e
  let f : (⨁ _ : I, IntCyclic p) ≃+ K × (⨁ _ : I, IntCyclic p) :=
    { toFun := fun x => (0,x), invFun := Prod.snd, left_inv := fun _ => rfl,
      right_inv := fun x => Prod.ext (hK' x.1).symm rfl, map_add' := by simp }
  exact f.trans e'

theorem exponent_map {G : Type u} {H : Type v} [Group G] [Group H] {p : ℕ} (f : G →* H)
    (hf : Function.Surjective f) (h : ExponentDivides p G) : ExponentDivides p H := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  rw [← map_pow,h x,map_one]

theorem exponent_subgroup {G : Type u} [Group G] {p : ℕ} (S : Subgroup G)
    (h : ExponentDivides p G) : ExponentDivides p S :=
  fun x => Subtype.ext (h x.val)

theorem exponent_centerQuotient {G : Type u} [Group G] {p : ℕ} (h : ExponentDivides p G) :
    ExponentDivides p (CenterQuotient G) :=
  exponent_map (QuotientGroup.mk' (Subgroup.center G)) (QuotientGroup.mk'_surjective _) h

theorem choose_two_dvd_odd {p : ℕ} (h : Odd p) : p ∣ p.choose 2 := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  rw [Nat.choose_two_right,show p-1 = 2*k by omega,show p*(2*k) = (p*k)*2 by ac_rfl]
  simp

section Powers
variable {A : Type u} {B : Type v} {D : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
variable {t : A →+ B →+ D}

theorem PairingGroup.pow_left (x : PairingGroup t) (n : ℕ) : (x^n).left = n • x.left := by
  induction n with
  | zero => rw [pow_zero,zero_nsmul]; rfl
  | succ n ih => rw [pow_succ,mul_left,ih,succ_nsmul]

theorem PairingGroup.pow_right (x : PairingGroup t) (n : ℕ) : (x^n).right = n • x.right := by
  induction n with
  | zero => rw [pow_zero,zero_nsmul]; rfl
  | succ n ih => rw [pow_succ,mul_right,ih,succ_nsmul]

theorem PairingGroup.pow_center (x : PairingGroup t) (n : ℕ) :
    (x^n).center = n • x.center + n.choose 2 • t x.left x.right := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ,mul_center,ih,pow_left,map_nsmul,AddMonoidHom.nsmul_apply,
      succ_nsmul,Nat.choose_succ_succ,Nat.choose_one_right,add_nsmul]
    ac_rfl

def PairingGroup.torsionSlice (p : ℕ) (hA : ∀ x : A, p • x = 0) : Subgroup (PairingGroup t) where
  carrier := {x | p • x.center = 0}
  one_mem' := nsmul_zero _
  mul_mem' := by
    intro a b ha hb
    change p • a.center = 0 at ha
    change p • b.center = 0 at hb
    change p • (a*b).center = 0
    have ht : p • t a.left b.right = 0 := by
      rw [← AddMonoidHom.nsmul_apply,← map_nsmul,hA,map_zero]
      rfl
    rw [mul_center,nsmul_add,nsmul_add,ha,hb,ht,zero_add,zero_add]
  inv_mem' := by
    intro a ha
    change p • a.center = 0 at ha
    change p • (a⁻¹).center = 0
    have ht : p • t a.left a.right = 0 := by
      rw [← AddMonoidHom.nsmul_apply,← map_nsmul,hA,map_zero]
      rfl
    rw [inv_center,nsmul_add,smul_neg,ha,ht,neg_zero,zero_add]

theorem PairingGroup.torsionSlice_iff {p : ℕ} (hp : Odd p)
    (hA : ∀ x : A, p • x = 0) (hB : ∀ x : B, p • x = 0) (x : PairingGroup t) :
    x ∈ torsionSlice p hA ↔ x ^ p = 1 := by
  obtain ⟨k,hk⟩ := choose_two_dvd_odd hp
  have hx : p • t x.left x.right = 0 := by
    rw [← AddMonoidHom.nsmul_apply,← map_nsmul,hA,map_zero]
    rfl
  have hc : (x^p).center = p • x.center := by
    rw [pow_center,hk,mul_comm p k,mul_smul,hx,nsmul_zero,add_zero]
  constructor
  · intro h
    exact extensionality ((pow_left x p).trans (hA _)) ((pow_right x p).trans (hB _)) (hc.trans h)
  · intro h
    exact hc.symm.trans (congrArg PairingGroup.center h)

theorem PairingGroup.slice_exponent {p : ℕ} (hp : Odd p)
    (hA : ∀ x : A, p • x = 0) (hB : ∀ x : B, p • x = 0) :
    ExponentDivides p (torsionSlice (t:=t) p hA) :=
  fun x => Subtype.ext ((torsionSlice_iff hp hA hB x.val).mp x.property)
end Powers

#print axioms prime_cyclic_coordinates
#print axioms PairingGroup.torsionSlice_iff
end
end IU.Root.Ch17.JointGroups
