import IUMembership
import IUCore

/-! Transitive membership semantics for §8.2.1. All variable assignments
and all games below are restricted to the given model. -/
noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082
open InvariantsUniversality.JPCube (Cantor fairHaar)
open ZFSet

abbrev Z := ZFSet.{0}

/-- The external enumeration of the standard natural numbers of a
transitive model. Membership of this set is the Infinity clause. -/
def numbers : Z := ZFSet.range nat

structure ZFModel (M : Z) : Prop where
  down : ∀ {a b : Z}, b ∈ M → a ∈ b → a ∈ M
  base : BaseFragment M
  infinity : numbers ∈ M
  separation : ∀ (a : Z), a ∈ M → ∀ (v : List Z), (∀ x ∈ v, x ∈ M) →
    ∀ φ : Formula, φ.Scoped (v.length + 1) →
      ∃ b ∈ M, ∀ x ∈ M, x ∈ b ↔ x ∈ a ∧ φ.Realize M (x :: v)
  replacement : ∀ (a : Z), a ∈ M → ∀ (v : List Z), (∀ x ∈ v, x ∈ M) →
    ∀ φ : Formula, φ.Scoped (v.length + 2) →
      (∀ x ∈ a, ∃! y, y ∈ M ∧ φ.Realize M (y :: x :: v)) →
      ∃ b ∈ M, ∀ y ∈ M, y ∈ b ↔ ∃ x ∈ a, φ.Realize M (y :: x :: v)

variable {M : Z}

theorem nat_mem_numbers (n : ℕ) : nat n ∈ numbers :=
  ZFSet.mem_range_self (f:=nat) n

theorem ZFModel.nat_mem (z : ZFModel M) (n : ℕ) : nat n ∈ M :=
  z.down z.infinity (nat_mem_numbers n)

theorem ZFModel.empty (z : ZFModel M) : (∅ : Z) ∈ M := by
  simpa [nat] using z.nat_mem 0

/-- The closure library takes a preorder only to project its transitivity
field. The empty preorder supplies it without a forcing assumption. -/
def ZFModel.emptyOrder (z : ZFModel M) : InternalForcing M where
  down := z.down
  carrier := ∅
  orderCode := ∅
  carrier_mem := z.empty
  order_mem := z.empty
  order_sub := empty_subset _
  refl := fun p => (notMem_empty _ p.property).elim
  trans := fun h => (notMem_empty _ h).elim

theorem ZFModel.ground (z : ZFModel M) : GroundBase M :=
  groundBase z.emptyOrder z.base

def ipow (M a : Z) : Z := ZFSet.sep (fun x => x ∈ M) (powerset a)

@[simp] theorem mem_ipow {x a : Z} : x ∈ ipow M a ↔ x ⊆ a ∧ x ∈ M := by
  rw [ipow, mem_sep, mem_powerset]

theorem ZFModel.ipow_mem (z : ZFModel M) {a : Z} (ha : a ∈ M) : ipow M a ∈ M := by
  obtain ⟨b, hb, spec⟩ := z.base.internal_power z.emptyOrder ha
  have e : ipow M a = b := by
    refine ZFSet.ext fun x => ?_
    rw [mem_ipow]
    exact ⟨fun h => (spec x h.2).mpr h.1,
      fun h => ⟨(spec x (z.down hb h)).mp h, z.down hb h⟩⟩
  rwa [e]

abbrev realIn (M : Z) (x : Cantor) := real x ∈ M

def playCode (p : ℕ → ℕ) : Z := graph (fun n => nat (p n))
abbrev playIn (M : Z) (p : ℕ → ℕ) := playCode p ∈ M

def listCode (w : List ℕ) : Z :=
  ZFSet.range fun i : Fin w.length => pair (nat i.val) (nat (w.get i))

def strategyCode (s : List ℕ → ℕ) : Z :=
  ZFSet.range fun w : List ℕ => pair (listCode w) (nat (s w))

def before (p : ℕ → ℕ) (n : ℕ) : List ℕ :=
  List.ofFn (fun j : Fin n => p j.val)

def follows (s : List ℕ → ℕ) (i : Bool) (p : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, p (2*n + i.toNat) = s (before p (2*n + i.toNat))

def AD (M : Z) : Prop :=
  ∀ W ∈ M, (∀ x ∈ W, ∃ p : ℕ → ℕ, x = playCode p) →
    ∃ i : Bool, ∃ s : List ℕ → ℕ, strategyCode s ∈ M ∧
      ∀ p : ℕ → ℕ, playIn M p → follows s i p →
        (playCode p ∈ W ↔ i = false)

def holds (R : Z) (x y : Cantor) : Prop :=
  pair (real x) (real y) ∈ R

def Typed (M R : Z) : Prop :=
  ∀ p ∈ R, ∃ x y : Cantor, realIn M x ∧ realIn M y ∧ p = pair (real x) (real y)

def Total (M R : Z) : Prop :=
  ∀ x, realIn M x → ∃ y, realIn M y ∧ holds R x y

theorem playCode_injective : Function.Injective playCode := by
  intro p q h
  have he : (fun n => nat (p n)) = (fun n => nat (q n)) := graph_injective h
  exact funext fun n => nat_injective (congrFun he n)

theorem real_subset (x : Cantor) : real x ⊆ numbers := by
  intro w hw
  obtain ⟨i,rfl⟩ := mem_range.mp hw
  exact nat_mem_numbers i.val

theorem subset_is_real {a : Z} (h : a ⊆ numbers) : ∃ x : Cantor, a = real x := by
  classical
  let x : Cantor := fun i => decide (nat i ∈ a)
  refine ⟨x, ZFSet.ext fun b => ?_⟩
  by_cases hb : b ∈ numbers
  · obtain ⟨i,rfl⟩ := mem_range.mp hb
    rw [mem_real]; simp [x]
  · exact ⟨fun ha => (hb (h ha)).elim, fun hx => (hb (real_subset x hx)).elim⟩

theorem mem_tapes {a : Z} :
    a ∈ ipow M numbers ↔ ∃ x, realIn M x ∧ a = real x := by
  rw [mem_ipow]
  constructor
  · rintro ⟨h,hm⟩
    obtain ⟨x,rfl⟩ := subset_is_real h
    exact ⟨x,hm,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨real_subset x,hx⟩

end IU821Internal
