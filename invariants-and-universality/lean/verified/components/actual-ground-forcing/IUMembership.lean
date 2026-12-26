import IUGroundBase

/-!
# A first-order language for the finite ground fragment

Variables are de Bruijn indices with index zero for the newest variable.
The only term constructor beyond variables abbreviates a formula defining
an ordered pair. The model interpretation uses the membership definition
of that relation. Scope checking makes the default in direct evaluation
irrelevant and the pair-free test allows the basic axioms to be interpreted
before proving closure under pairing.
-/

namespace IUActualGroundForcing.Membership

universe u

inductive Term where
  | var (i : Nat)
  | pair (a b : Term)

inductive Formula where
  | eq (a b : Term)
  | mem (a b : Term)
  | conj (a b : Formula)
  | disj (a b : Formula)
  | imp (a b : Formula)
  | iff (a b : Formula)
  | neg (a : Formula)
  | all (a : Formula)
  | ex (a : Formula)
  | ball (t : Term) (a : Formula)
  | bex (t : Term) (a : Formula)

def Term.Scoped (t : Term) (n : Nat) : Bool :=
  match t with
  | .var i => decide (i < n)
  | .pair a b => a.Scoped n && b.Scoped n

def Term.Pure : Term → Bool
  | .var _ => true
  | .pair _ _ => false

def Formula.Scoped (φ : Formula) (n : Nat) : Bool :=
  match φ with
  | .eq a b | .mem a b => a.Scoped n && b.Scoped n
  | .conj a b | .disj a b | .imp a b | .iff a b => a.Scoped n && b.Scoped n
  | .neg a => a.Scoped n
  | .all a | .ex a => a.Scoped (n + 1)
  | .ball t a | .bex t a => t.Scoped n && a.Scoped (n + 1)

def Formula.Pure : Formula → Bool
  | .eq a b | .mem a b => a.Pure && b.Pure
  | .conj a b | .disj a b | .imp a b | .iff a b => a.Pure && b.Pure
  | .neg a | .all a | .ex a => a.Pure
  | .ball t a | .bex t a => t.Pure && a.Pure

def Term.eval (v : List ZFSet.{u}) : Term → ZFSet.{u}
  | .var i => v.getD i ∅
  | .pair a b => ZFSet.pair (a.eval v) (b.eval v)

def Formula.eval (M : ZFSet.{u}) (v : List ZFSet.{u}) : Formula → Prop
  | .eq a b => a.eval v = b.eval v
  | .mem a b => a.eval v ∈ b.eval v
  | .conj a b => a.eval M v ∧ b.eval M v
  | .disj a b => a.eval M v ∨ b.eval M v
  | .imp a b => a.eval M v → b.eval M v
  | .iff a b => a.eval M v ↔ b.eval M v
  | .neg a => ¬ a.eval M v
  | .all a => ∀ x ∈ M, a.eval M (x :: v)
  | .ex a => ∃ x ∈ M, a.eval M (x :: v)
  | .ball t a => ∀ x ∈ t.eval v, a.eval M (x :: v)
  | .bex t a => ∃ x ∈ t.eval v, a.eval M (x :: v)

/-- Relational semantics for terms. The variable case uses assignment
lookup with no default. The pair case is a formula of membership alone. -/
def Term.Denotes (M : ZFSet.{u}) (v : List ZFSet.{u}) (t : Term) (z : ZFSet.{u}) : Prop :=
  match t with
  | .var i => v[i]? = some z
  | .pair a b => ∃ x ∈ M, ∃ y ∈ M,
      a.Denotes M v x ∧ b.Denotes M v y ∧ BaseFormula.Ordered M x y z

/-- All quantifiers, including those introduced by abbreviations, range
over the model. No ambient pair function occurs in this interpretation. -/
def Formula.Realize (M : ZFSet.{u}) (v : List ZFSet.{u}) : Formula → Prop
  | .eq a b => ∃ x ∈ M, ∃ y ∈ M, a.Denotes M v x ∧ b.Denotes M v y ∧ x = y
  | .mem a b => ∃ x ∈ M, ∃ y ∈ M, a.Denotes M v x ∧ b.Denotes M v y ∧ x ∈ y
  | .conj a b => a.Realize M v ∧ b.Realize M v
  | .disj a b => a.Realize M v ∨ b.Realize M v
  | .imp a b => a.Realize M v → b.Realize M v
  | .iff a b => a.Realize M v ↔ b.Realize M v
  | .neg a => ¬ a.Realize M v
  | .all a => ∀ x ∈ M, a.Realize M (x :: v)
  | .ex a => ∃ x ∈ M, a.Realize M (x :: v)
  | .ball t a => ∃ y ∈ M, t.Denotes M v y ∧ ∀ x ∈ M, x ∈ y → a.Realize M (x :: v)
  | .bex t a => ∃ y ∈ M, t.Denotes M v y ∧ ∃ x ∈ M, x ∈ y ∧ a.Realize M (x :: v)

variable {M : ZFSet.{u}} (P : InternalForcing M)

private theorem branch {a b : Bool} (h : (a && b) = true ∨ BaseFragment M) :
    (a = true ∨ BaseFragment M) ∧ (b = true ∨ BaseFragment M) := by
  rcases h with h | B
  · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨.inl ha, .inl hb⟩
  exact ⟨.inr B, .inr B⟩

private def Valid (M : ZFSet.{u}) (v : List ZFSet.{u}) : Prop := ∀ x ∈ v, x ∈ M

private theorem extend {v : List ZFSet.{u}} {x} (hv : Valid M v) (hx : x ∈ M) :
    Valid M (x :: v) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  exact hv y h

include P

private theorem term_agreement (v : List ZFSet.{u}) (hv : Valid M v)
    (t : Term) (hs : t.Scoped v.length) (hp : t.Pure = true ∨ BaseFragment M) :
    t.eval v ∈ M ∧ ∀ z ∈ M, t.Denotes M v z ↔ z = t.eval v := by
  induction t with
  | var i =>
    have hi : i < v.length := of_decide_eq_true hs
    simp only [Term.eval, Term.Denotes, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some, Option.some.injEq]
    exact ⟨hv _ (List.getElem_mem hi), fun _ _ => eq_comm⟩
  | pair a b iha ihb =>
    have B : BaseFragment M := hp.resolve_left (by simp [Term.Pure])
    obtain ⟨sa, sb⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨ha, ea⟩ := iha sa (.inr B)
    obtain ⟨hb, eb⟩ := ihb sb (.inr B)
    refine ⟨(groundBase P B).pair ha hb, ?_⟩
    intro z hz
    rw [Term.Denotes, Term.eval, ← BaseFormula.ordered_iff P hz]
    constructor
    · rintro ⟨x, hx, y, hy, ax, by', h⟩
      rwa [← (ea x hx).mp ax, ← (eb y hy).mp by']
    · exact fun h => ⟨_, ha, _, hb, (ea _ ha).mpr rfl, (eb _ hb).mpr rfl, h⟩

private theorem agreement (v : List ZFSet.{u}) (hv : Valid M v)
    (φ : Formula) (hs : φ.Scoped v.length) (hp : φ.Pure = true ∨ BaseFragment M) :
    φ.Realize M v ↔ φ.eval M v := by
  induction φ generalizing v with
  | eq a b | mem a b =>
    obtain ⟨sa, sb⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨pa, pb⟩ := branch hp
    obtain ⟨ha, ea⟩ := term_agreement P v hv a sa pa
    obtain ⟨hb, eb⟩ := term_agreement P v hv b sb pb
    rw [Formula.Realize, Formula.eval]
    constructor
    · rintro ⟨x, hx, y, hy, ax, by', h⟩
      rwa [← (ea x hx).mp ax, ← (eb y hy).mp by']
    · exact fun h => ⟨_, ha, _, hb, (ea _ ha).mpr rfl, (eb _ hb).mpr rfl, h⟩
  | conj a b iha ihb | disj a b iha ihb | imp a b iha ihb | iff a b iha ihb =>
    obtain ⟨sa, sb⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨pa, pb⟩ := branch hp
    rw [Formula.Realize, Formula.eval, iha v hv sa pa, ihb v hv sb pb]
  | neg a ih =>
    rw [Formula.Realize, Formula.eval, ih v hv hs hp]
  | all a ih =>
    rw [Formula.Realize, Formula.eval]
    exact forall_congr' fun x => imp_congr_ctx Iff.rfl fun hx =>
      ih (x :: v) (extend hv hx) hs hp
  | ex a ih =>
    rw [Formula.Realize, Formula.eval]
    exact exists_congr fun x => and_congr_right fun hx =>
      ih (x :: v) (extend hv hx) hs hp
  | ball t a ih =>
    obtain ⟨st, sa⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨pt, pa⟩ := branch hp
    obtain ⟨ht, et⟩ := term_agreement P v hv t st pt
    rw [Formula.Realize, Formula.eval]
    constructor
    · rintro ⟨y, hy, ey, h⟩ x hx
      obtain rfl := (et _ hy).mp ey
      have hm := P.down ht hx
      exact (ih (x :: v) (extend hv hm) sa pa).mp (h x hm hx)
    · intro h
      exact ⟨_, ht, (et _ ht).mpr rfl, fun x hm hx =>
        (ih (x :: v) (extend hv hm) sa pa).mpr (h x hx)⟩
  | bex t a ih =>
    obtain ⟨st, sa⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨pt, pa⟩ := branch hp
    obtain ⟨ht, et⟩ := term_agreement P v hv t st pt
    rw [Formula.Realize, Formula.eval]
    constructor
    · rintro ⟨y, hy, ey, x, hm, hx, h⟩
      obtain rfl := (et _ hy).mp ey
      exact ⟨x, hx, (ih (x :: v) (extend hv hm) sa pa).mp h⟩
    · rintro ⟨x, hx, h⟩
      have hm := P.down ht hx
      exact ⟨_, ht, (et _ ht).mpr rfl, x, hm, hx,
        (ih (x :: v) (extend hv hm) sa pa).mpr h⟩

theorem realize_iff (B : BaseFragment M) (φ : Formula) (h : φ.Scoped 0) :
    φ.Realize M [] ↔ φ.eval M [] :=
  agreement P [] (by simp [Valid]) φ h (.inr B)

theorem pure_iff (φ : Formula) (h : φ.Scoped 0) (hp : φ.Pure) :
    φ.Realize M [] ↔ φ.eval M [] :=
  agreement P [] (by simp [Valid]) φ h (.inl hp)

end IUActualGroundForcing.Membership
