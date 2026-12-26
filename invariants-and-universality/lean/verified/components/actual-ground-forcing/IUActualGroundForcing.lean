import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Rank

/-!
One fixed transitive set, a preorder coded in that set and a supplied generic filter.
The relation points from stronger to weaker conditions. All names, tables and values
are genuine ZF sets in the same universe.
-/

noncomputable section
namespace IUActualGroundForcing

universe u
open ZFSet

structure InternalForcing (M : ZFSet.{u}) where
  down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M
  carrier : ZFSet.{u}
  orderCode : ZFSet.{u}
  carrier_mem : carrier ∈ M
  order_mem : orderCode ∈ M
  order_sub : orderCode ⊆ prod carrier carrier
  refl : ∀ p : ↥carrier, pair p.val p.val ∈ orderCode
  trans : ∀ {p q r : ↥carrier}, pair p.val q.val ∈ orderCode →
    pair q.val r.val ∈ orderCode → pair p.val r.val ∈ orderCode

variable {M : ZFSet.{u}} (P : InternalForcing M)

abbrev InternalForcing.Conditions := ↥P.carrier

def InternalForcing.le (p q : P.Conditions) : Prop :=
  pair p.val q.val ∈ P.orderCode

structure Generic (G : Set P.Conditions) : Prop where
  nonempty : G.Nonempty
  directed : ∀ ⦃p q⦄, p ∈ G → q ∈ G → ∃ r ∈ G, P.le r p ∧ P.le r q
  upward : ∀ ⦃p q⦄, p ∈ G → P.le p q → q ∈ G
  meets : ∀ {D : ZFSet.{u}}, D ∈ M → D ⊆ P.carrier →
    (∀ p : P.Conditions, ∃ q : P.Conditions, P.le q p ∧ q.val ∈ D) →
    ∃ p ∈ G, p.val ∈ D

/-- Elementary closure under unordered pairing, union and Cartesian product.
Product can equivalently be obtained by pairing, union, internal power set and separation. -/
structure GroundBase (M : ZFSet.{u}) : Prop where
  upair : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ({x,y} : ZFSet) ∈ M
  sUnion : ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ZFSet.sUnion x ∈ M
  prod : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ZFSet.prod x y ∈ M

theorem GroundBase.singleton (B : GroundBase M) {x} (hx : x ∈ M) :
    ({x} : ZFSet) ∈ M := by simpa using B.upair hx hx

theorem GroundBase.pair (B : GroundBase M) {x y} (hx : x ∈ M) (hy : y ∈ M) :
    ZFSet.pair x y ∈ M := B.upair (B.singleton hx) (B.upair hx hy)

theorem GroundBase.union (B : GroundBase M) {x y} (hx : x ∈ M) (hy : y ∈ M) :
    x ∪ y ∈ M := B.sUnion (B.upair hx hy)

theorem child_bound {σ τ p : ZFSet.{u}} (h : pair σ p ∈ τ) :
    σ ∈ sUnion (sUnion τ) :=
  mem_sUnion.2 ⟨{σ}, mem_sUnion.2 ⟨pair σ p, h, mem_insert _ _⟩, mem_singleton.2 rfl⟩

theorem child_rank {σ τ p : ZFSet.{u}} (h : pair σ p ∈ τ) :
    σ.rank < τ.rank :=
  (rank_lt_of_mem (child_bound h)).trans_le ((rank_sUnion_le _).trans (rank_sUnion_le _))

include P in
theorem InternalForcing.child_mem {σ τ p : ZFSet.{u}} (hτ : τ ∈ M)
    (h : pair σ p ∈ τ) : σ ∈ M :=
  P.down (P.down (P.down hτ h) (mem_insert _ _)) (mem_singleton.2 rfl)

def HereditaryName (τ : ZFSet.{u}) : Prop :=
  ∀ e ∈ τ, ∃ (σ : ZFSet.{u}) (p : P.Conditions) (_ : pair σ p.val ∈ τ),
    e = pair σ p.val ∧ HereditaryName σ
termination_by τ.rank
decreasing_by exact child_rank (by assumption)

variable (G : Set P.Conditions)

abbrev Entries (τ : ZFSet.{u}) :=
  {a : ↥(sUnion (sUnion τ)) × P.Conditions //
    pair a.1.val a.2.val ∈ τ ∧ a.2 ∈ G}

def val (τ : ZFSet.{u}) : ZFSet.{u} :=
  range fun a : Entries P G τ => val a.val.1.val
termination_by τ.rank
decreasing_by exact child_rank a.property.1

theorem mem_val (τ z : ZFSet.{u}) :
    z ∈ val P G τ ↔ ∃ (σ : ZFSet.{u}) (p : P.Conditions),
      pair σ p.val ∈ τ ∧ p ∈ G ∧ z = val P G σ := by
  rw [val, mem_range]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, _, a.property.1, a.property.2, ha.symm⟩
  · rintro ⟨σ, p, h, hp, rfl⟩
    exact ⟨⟨(⟨σ, child_bound h⟩, p), h, hp⟩, rfl⟩

def extension : ZFSet.{u} :=
  range fun a : {x : ↥M // HereditaryName P x.val} => val P G a.val.val

def checkName (x : ZFSet.{u}) : ZFSet.{u} :=
  range fun a : ↥x × P.Conditions => pair (checkName a.1.val) a.2.val
termination_by x
decreasing_by exact a.1.property

def genericName : ZFSet.{u} :=
  range fun p : P.Conditions => pair (checkName P p.val) p.val

theorem mem_checkName (x z : ZFSet.{u}) :
    z ∈ checkName P x ↔ ∃ y ∈ x, ∃ p ∈ P.carrier, z = pair (checkName P y) p := by
  rw [checkName, mem_range]
  constructor
  · rintro ⟨⟨y,p⟩, rfl⟩
    exact ⟨_, y.property, _, p.property, rfl⟩
  · rintro ⟨y, hy, p, hp, rfl⟩
    exact ⟨(⟨y,hy⟩, ⟨p,hp⟩), rfl⟩

theorem mem_genericName (z : ZFSet.{u}) :
    z ∈ genericName P ↔ ∃ p ∈ P.carrier, z = pair (checkName P p) p := by
  rw [genericName, mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, p.property, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p,hp⟩, rfl⟩

/-- One direction of the joint recursion. The density clause is inlined,
so every recursive call descends through an entry on each side. -/
def atomicSide (p : P.Conditions) (σ τ : ZFSet.{u})
    (f : ∀ (x y : ZFSet.{u}) (r t : P.Conditions), pair x r.val ∈ σ →
      pair y t.val ∈ τ → P.Conditions → Prop) : Prop :=
  ∀ (x : ZFSet.{u}) (r : P.Conditions) (hx : pair x r.val ∈ σ),
  ∀ q : P.Conditions, P.le q p → P.le q r →
  ∀ w : P.Conditions, P.le w q →
  ∃ (s : P.Conditions) (y : ZFSet.{u}) (t : P.Conditions), P.le s w ∧
    ∃ hy : pair y t.val ∈ τ, P.le s t ∧ f x y r t hx hy s

def AtomicForcesEq (p : P.Conditions) (σ τ : ZFSet.{u}) : Prop :=
  atomicSide P p σ τ (fun x y _ _ _ _ s => AtomicForcesEq s x y) ∧
  atomicSide P p τ σ (fun x y _ _ _ _ s => AtomicForcesEq s x y)
termination_by max σ.rank τ.rank
decreasing_by
  · exact max_lt ((child_rank (by assumption)).trans_le (le_max_left _ _))
      ((child_rank (by assumption)).trans_le (le_max_right _ _))
  · exact max_lt ((child_rank (by assumption)).trans_le (le_max_right _ _))
      ((child_rank (by assumption)).trans_le (le_max_left _ _))

def AtomicForcesMem (p : P.Conditions) (σ τ : ZFSet.{u}) : Prop :=
  ∀ q : P.Conditions, P.le q p →
  ∃ (s : P.Conditions) (x : ZFSet.{u}) (r : P.Conditions),
    P.le s q ∧ pair x r.val ∈ τ ∧ P.le s r ∧ AtomicForcesEq P s σ x

theorem atomicForcesMem_iff (p : P.Conditions) (σ τ : ZFSet.{u}) :
    AtomicForcesMem P p σ τ ↔ ∀ q : P.Conditions, P.le q p →
    ∃ (s : P.Conditions) (x : ZFSet.{u}) (r : P.Conditions),
      P.le s q ∧ pair x r.val ∈ τ ∧ P.le s r ∧ AtomicForcesEq P s σ x :=
  Iff.rfl

theorem atomicForcesEq_iff (p : P.Conditions) (σ τ : ZFSet.{u}) :
    AtomicForcesEq P p σ τ ↔
    (∀ (x : ZFSet.{u}) (r : P.Conditions), pair x r.val ∈ σ →
      ∀ q : P.Conditions, P.le q p → P.le q r → AtomicForcesMem P q x τ) ∧
    (∀ (x : ZFSet.{u}) (r : P.Conditions), pair x r.val ∈ τ →
      ∀ q : P.Conditions, P.le q p → P.le q r → AtomicForcesMem P q x σ) := by
  rw [AtomicForcesEq]
  simp only [atomicSide, exists_prop, AtomicForcesMem]

def groundMembershipTable (τ : ZFSet.{u}) : ZFSet.{u} :=
  pairSep (fun p q => ∃ hq : q ∈ P.carrier,
    AtomicForcesMem P ⟨q, hq⟩ (checkName P p) τ) P.carrier P.carrier

end IUActualGroundForcing
