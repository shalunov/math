module
public import IU156RingZero

/-! Theorem 15.6.1, lines 896–911. The order h, the relation z and the
diagonal product t on a label for the bounded ring construction. -/
@[expose] public section
open scoped Cardinal DirectSum Classical
open IU.Root.Packing
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Integral.Bounded
open SemigroupTests (Label)
noncomputable section

abbrev Theory := Set (RingWord × RingWord)
abbrev D (c : Cardinal.{u}) (E : Theory) := killedBy (SmallDivisible c) (modulus E)

structure Letter (c : Cardinal.{u}) (E : Theory) where
  name : Label c
  h : ℕ
  z : D c E
  t : D c E
  hd : (h : ℤ) ∣ (modulus E : ℤ)
  ht : (h : ℤ) • t = 0
  pair : ∀ p ∈ pairs E, p.1 • t + p.2 • t = 0
  unary : ∀ p ∈ Integral.unary E, (p.1 / (h : ℤ)) • z = p.2 • t

variable {c : Cardinal.{u}} {E : Theory}

abbrev U (c : Cardinal.{u}) (E : Theory) := ⨁ i : Letter c E, IntCyclic i.h

theorem D_card (hc : ℵ₀ ≤ c) : Cardinal.mk (D c E) ≤ c :=
  (Cardinal.mk_subtype_le _).trans_eq (smallDivisible_card hc)

theorem U_card (hc : ℵ₀ ≤ c) : Cardinal.mk (U c E) ≤ c := by
  have hs : Cardinal.mk (Slot c) ≤ c := (Cardinal.mk_ord_toType c).le
  let f (i : Letter c E) := ((i.name,i.h),i.z,i.t)
  have hf : Function.Injective f := by
    rintro ⟨a,b,d,t,_⟩ ⟨a',b',d',t',_⟩ hh
    simp only [f,Prod.mk.injEq] at hh
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := hh
    rfl
  apply cyclicSum_card_le Letter.h hc
  exact (Cardinal.mk_le_of_injective hf).trans
    (slot_card_pair hc (by
      rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0]
      exact (mul_le_mul' (slot_card_pair hc hs (slot_card_pair hc hs hs)) hc).trans_eq
        (Cardinal.mul_eq_self hc)) (slot_card_pair hc (D_card hc) (D_card hc)))

variable (r : Label c → Label c → D c E)

def ok (i j : Letter c E) : Prop :=
  ((i.h : ℤ) • r i.name j.name = 0 ∧ (j.h : ℤ) • r i.name j.name = 0) ∧
  ∀ p ∈ pairs E, p.1 • r i.name j.name + p.2 • r j.name i.name = 0

def entry (i j : Letter c E) : D c E :=
  if i = j then i.t else if ok r i j ∧ ok r j i then r i.name j.name else 0

def F : U c E →+ U c E →+ D c E := formsOnCyclicSums Letter.h Letter.h (entry r)

abbrev basis (i : Letter c E) := gen Letter.h i

theorem F_entry (i j : Letter c E) : F r (basis i) (basis j) = entry r i j := by
  rw [F,basis,basis,gen,gen,formsOnCyclicSums_generator]
  unfold clippedValue
  apply ite_eq_left
  by_cases h : i = j
  · subst j
    simpa only [entry,ite_true] using And.intro i.ht i.ht
  rw [entry,ite_eq_right h]
  split
  · next h => exact h.1.1
  · exact ⟨smul_zero _,smul_zero _⟩

theorem F_diag (i : Letter c E) : F r (basis i) (basis i) = i.t := by
  rw [F_entry,entry,ite_eq_left rfl]

theorem F_pair (p : ℤ × ℤ) (hp : p ∈ pairs E) (x y : U c E) :
    p.1 • F r x y + p.2 • F r y x = 0 := by
  have h : p.1 • F r + p.2 • (F r).flip = 0 := by
    apply cyclicSums_form_ext Letter.h Letter.h
    intro i j
    change p.1 • F r (basis i) (basis j) + p.2 • F r (basis j) (basis i) = 0
    by_cases eq : i = j
    · subst j
      rw [F_diag]
      exact i.pair p hp
    rw [F_entry,F_entry,entry,entry,ite_eq_right eq,ite_eq_right (Ne.symm eq)]
    by_cases h : ok r i j ∧ ok r j i
    · rw [ite_eq_left h,ite_eq_left h.symm]
      exact h.1.2 p hp
    · have h' : ¬ (ok r j i ∧ ok r i j) := fun hf => h hf.symm
      rw [ite_eq_right h,ite_eq_right h',smul_zero,smul_zero,add_zero]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-- Polarization makes the scalar multiple of the diagonal additive. -/
def diagonal (p : ℤ × ℤ) (hp : p ∈ unary E) : U c E →+ D c E where
  toFun x := p.2 • F r x x
  map_zero' := by rw [map_zero,smul_zero]
  map_add' x y := by
    simp only [map_add,AddMonoidHom.add_apply,smul_add]
    have h : p.2 • F r y x + p.2 • F r x y = 0 :=
      F_pair r (p.2,p.2) (polarization_mem hp) y x
    rw [add_assoc,← add_assoc (p.2 • F r y x),h,zero_add]

#print axioms U_card
#print axioms F_pair
#print axioms diagonal
end
end IU.Root.Ch17.JointGroups.Boundary.Integral.Bounded
