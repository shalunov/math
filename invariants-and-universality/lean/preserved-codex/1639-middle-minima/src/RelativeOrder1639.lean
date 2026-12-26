import Pieces1639

/-! Stable relative orders in the torsion part. The maximum stable order
is a local exponent, since orders of two commuting elements give their lcm. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {D : Type u} [AddCommGroup D] {A : B → AddSubgroup D}
    {S T : Set (B × D)} {x y : D}

def ord (S : Set (B × D)) (p : B) (x : D) : ℕ :=
  addOrderOf ((QuotientAddGroup.mk' (span S p)) x)

theorem rel {z : ℤ} : (ord S p x : ℤ) ∣ z ↔ z • x ∈ span S p := by
  rw [ord,addOrderOf_dvd_iff_zsmul_eq_zero,← map_zsmul]
  exact QuotientAddGroup.eq_zero_iff _

theorem relN {z : ℕ} : ord S p x ∣ z ↔ z • x ∈ span S p := by
  rw [ord,addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul]
  exact QuotientAddGroup.eq_zero_iff _

theorem rel_one : ord S p x = 1 ↔ x ∈ span S p := by
  have h := relN (S := S) (p := p) (x := x) (z := 1)
  simpa only [Nat.dvd_one,one_smul] using h

def Fixed (S : Set (B × D)) (p : B) (x : D) (d : ℕ) : Prop :=
  ∀ r, ⊥ < r → r ≤ p → ord S r x = d

theorem stabilize (S : Set (B × D)) (hp : ⊥ < p) (x : D) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ Fixed S q x (ord S q x) :=
  stabilize_dvd (fun q => ord S q x)
    (fun _ _ h => relN.mpr (smaller h (relN.mp dvd_rfl))) p hp

def Legal (A : B → AddSubgroup D) (S : Set (B × D)) : Prop :=
  ∀ i ∈ S, ⊥ < i.1 ∧ i.2 ∈ A i.1

theorem Legal.sub (h : Legal A S) (ha : Antitone A) : span S p ≤ A p :=
  span_le fun _ _ ht hp => ha hp (h _ ht).2

def Attains (A : B → AddSubgroup D) (S : Set (B × D)) (p : B) (d : ℕ) : Prop :=
  ∃ r, ⊥ < r ∧ r ≤ p ∧ ∃ x, x ∈ A r ∧ Fixed S r x d

variable {N d : ℕ}

theorem Attains.bound (h : Attains A S p d) (hn : 0 < N)
    (he : ∀ q, ∀ x ∈ A q, N • x = 0) : 0 < d ∧ d ≤ N := by
  obtain ⟨r,hr,-,x,hx,h⟩ := h
  have ht : d ∣ N := by
    rw [← h _ hr le_rfl,relN,he r x hx]
    exact (span _ _).zero_mem
  exact ⟨Nat.pos_of_dvd_of_pos ht hn,Nat.le_of_dvd hn ht⟩

theorem Fixed.combine {a b : ℕ} (ha : Fixed S p x a) (hb : Fixed S p y b)
    (h₁ : a ≠ 0) (h₂ : b ≠ 0) :
    Fixed S p ((a / a.factorizationLCMLeft b) • x +
      (b / a.factorizationLCMRight b) • y) (Nat.lcm a b) := by
  intro r hr he
  let f := QuotientAddGroup.mk' (span S r)
  have hx : addOrderOf (f x) = a := ha r hr he
  have hy : addOrderOf (f y) = b := hb r hr he
  have h := (show AddCommute (f x) (f y) from add_comm _ _).addOrderOf_add_nsmul_eq_lcm
    (hx.trans_ne h₁) (hy.trans_ne h₂)
  rw [hx,hy] at h
  rw [ord,map_add,map_nsmul,map_nsmul]
  exact h

theorem ceiling (ha : Antitone A) (hn : 0 < N) (he : ∀ q, ∀ x ∈ A q, N • x = 0)
    (h : ∀ d', Attains A S p d' → d' ≤ d)
    (hx : x ∈ A q) (hf : Fixed S q x d) (hq : ⊥ < q) (hqp : q ≤ p)
    (hr : ⊥ < r) (hrq : r ≤ q) (hy : y ∈ A r) :
    ∃ s, ⊥ < s ∧ s ≤ r ∧ d • y ∈ span S s := by
  obtain ⟨s,hs,hsr,hy'⟩ := stabilize S hr y
  have heq := hsr.trans hrq
  have hd := (Attains.bound (A := A) (S := S) (p := p) (d := d)
    ⟨q,hq,hqp,x,hx,hf⟩ hn he).1
  have hd' := (Attains.bound (A := A) (S := S) (p := p) (d := ord S s y)
    ⟨s,hs,heq.trans hqp,y,ha hsr hy,hy'⟩ hn he).1
  have hf' : Fixed S s x d := fun _ hu hh => hf _ hu (hh.trans heq)
  have hc := hf'.combine hy' hd.ne' hd'.ne'
  have hm := h _ ⟨s,hs,heq.trans hqp,_,(A s).add_mem ((A s).nsmul_mem (ha heq hx) _)
    ((A s).nsmul_mem (ha hsr hy) _),hc⟩
  have eq := le_antisymm hm (Nat.le_of_dvd (Nat.lcm_pos hd hd') (Nat.dvd_lcm_left _ _))
  exact ⟨s,hs,hsr,relN.mp (eq ▸ Nat.dvd_lcm_right d (ord S s y))⟩

end IU1639.NamedGroup.Middle
