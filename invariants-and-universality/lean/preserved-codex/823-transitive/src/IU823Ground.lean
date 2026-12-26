import IUMembership
import IUCore

open IUActualGroundForcing IUActualGroundForcing.Membership
open IU1082 (nat)
noncomputable section
namespace IU823

abbrev U := ZFSet.{0}
abbrev Fm := IUActualGroundForcing.Membership.Formula
abbrev om : U := ZFSet.range nat

def seqCode (p : ℕ → ℕ) : U :=
  IU1082.graph (fun n => IU1082.nat (p n))

def hist {n : ℕ} (h : Fin n → ℕ) : U :=
  ZFSet.range fun j : Fin n =>
    ZFSet.pair (IU1082.nat j.val) (IU1082.nat (h j))

def Wins (M W : U) (i : ℕ) : Prop :=
  ∃ s ∈ M,
    (∀ n : ℕ, n % 2 = i →
      ∀ h : Fin n → ℕ, ∃! k : ℕ,
        ZFSet.pair (hist h) (IU1082.nat k) ∈ s) ∧
    ∀ p : ℕ → ℕ, seqCode p ∈ M →
      (∀ n : ℕ, n % 2 = i →
        ZFSet.pair (hist (fun j : Fin n => p j.val))
          (IU1082.nat (p n)) ∈ s) →
      (seqCode p ∈ W ↔ i = 0)

def AD (M : U) : Prop :=
  ∀ W ∈ M, (∀ z ∈ W, ∃ p : ℕ → ℕ, z = seqCode p) →
    Wins M W 0 ∨ Wins M W 1

def Separation (M : U) : Prop :=
  ∀ a ∈ M, ∀ v : List U, (∀ z ∈ v, z ∈ M) →
    ∀ φ : Fm, φ.Scoped (v.length + 1) = true →
      ∃ b ∈ M, ∀ x : U,
        x ∈ b ↔ x ∈ a ∧ φ.Realize M (x :: v)

def Replacement (M : U) : Prop :=
  ∀ a ∈ M, ∀ v : List U, (∀ z ∈ v, z ∈ M) →
    ∀ φ : Fm, φ.Scoped (v.length + 2) = true →
      (∀ x ∈ a, ∃! y : U,
        y ∈ M ∧ φ.Realize M (y :: x :: v)) →
      ∃ b ∈ M, ∀ y : U,
        y ∈ b ↔ y ∈ M ∧
          ∃ x ∈ a, φ.Realize M (y :: x :: v)

structure TransitiveZF (M : U) : Prop where
  transitive : ∀ ⦃x y : U⦄, x ∈ y → y ∈ M → x ∈ M
  omega : ZFSet.range IU1082.nat ∈ M
  base : BaseFragment M
  separation : Separation M
  replacement : Replacement M

namespace TransitiveZF
variable {M : U} (Z : TransitiveZF M)
include Z
theorem natural (n : ℕ) : nat n ∈ M :=
  Z.transitive (ZFSet.mem_range.mpr ⟨n,rfl⟩) Z.omega

-- The empty relation merely supplies the existing API's transitivity argument.
def emptyContext : InternalForcing M where
  down hy hx := Z.transitive hx hy
  carrier := ∅
  orderCode := ∅
  carrier_mem := by simpa [nat] using Z.natural 0
  order_mem := by simpa [nat] using Z.natural 0
  order_sub := fun _ h => (ZFSet.notMem_empty _ h).elim
  refl p := (ZFSet.notMem_empty _ p.property).elim
  trans h := (ZFSet.notMem_empty _ h).elim

theorem basic : GroundBase M := groundBase Z.emptyContext Z.base

theorem term {v : List U} (hv : ∀ x ∈ v, x ∈ M)
    {t : Term} (ht : t.Scoped v.length) :
    t.eval v ∈ M ∧ ∀ y ∈ M, t.Denotes M v y ↔ y = t.eval v := by
  induction t with
  | var i =>
    have hi : i < v.length := of_decide_eq_true ht
    simp only [Term.eval, Term.Denotes, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some, Option.some.injEq]
    exact ⟨hv _ (List.getElem_mem hi), fun _ _ => eq_comm⟩
  | pair a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨ma,ea⟩ := ia ha
    obtain ⟨mb,eb⟩ := ib hb
    refine ⟨Z.basic.pair ma mb, fun y hy => ?_⟩
    rw [Term.Denotes,Term.eval]
    constructor
    · rintro ⟨x,hx,z,hz,h₁,h₂,h⟩
      rw [← (ea _ hx).mp h₁, ← (eb _ hz).mp h₂]
      exact (BaseFormula.ordered_iff Z.emptyContext hy).mp h
    · intro h
      exact ⟨_,ma,_,mb,(ea _ ma).mpr rfl,(eb _ mb).mpr rfl,
        (BaseFormula.ordered_iff Z.emptyContext hy).mpr h⟩

theorem truth {v : List U} (hv : ∀ x ∈ v, x ∈ M)
    {φ : Formula} (h : φ.Scoped v.length) :
    φ.Realize M v ↔ φ.eval M v := by
  induction φ generalizing v with
  | eq a b | mem a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ma,ea⟩ := Z.term hv ha
    obtain ⟨mb,eb⟩ := Z.term hv hb
    rw [Formula.Realize,Formula.eval]
    constructor
    · rintro ⟨x,hx,y,hy,ax,by',hh⟩
      rwa [← (ea _ hx).mp ax, ← (eb _ hy).mp by']
    · exact fun hh => ⟨_,ma,_,mb,(ea _ ma).mpr rfl,(eb _ mb).mpr rfl,hh⟩
  | conj _ _ ia ib | disj _ _ ia ib | imp _ _ ia ib | iff _ _ ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    rw [Formula.Realize, Formula.eval, ia hv ha, ib hv hb]
  | neg _ ih => exact not_congr (ih hv h)
  | all a ih | ex a ih =>
    have step (x : U) (hx : x ∈ M) : a.Realize M (x::v) ↔ a.eval M (x::v) :=
      ih (by simp [hx]; exact hv) h
    simp only [Formula.Realize,Formula.eval]
    first
    | exact forall_congr' fun x => forall_congr' fun hx => step x hx
    | exact exists_congr fun x => and_congr_right fun hx => step x hx
  | ball t a ih | bex t a ih =>
    obtain ⟨ht,ha⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨mt,et⟩ := Z.term hv ht
    have step (x : U) (hx : x ∈ t.eval v) : a.Realize M (x::v) ↔ a.eval M (x::v) :=
      ih (by simp [Z.transitive hx mt]; exact hv) ha
    rw [Formula.Realize,Formula.eval]
    constructor
    · rintro ⟨y,hy,e,H⟩
      obtain rfl := (et y hy).mp e
      first
      | exact fun x hx => (step _ hx).mp (H x (Z.transitive hx mt) hx)
      | obtain ⟨x,_,hx,hx'⟩ := H; exact ⟨x,hx,(step _ hx).mp hx'⟩
    · intro H
      refine ⟨_,mt,(et _ mt).mpr rfl,?_⟩
      first
      | exact fun x _ hx => (step _ hx).mpr (H x hx)
      | obtain ⟨x,hx,hx'⟩ := H; exact ⟨x,Z.transitive hx mt,hx,(step _ hx).mpr hx'⟩

theorem sep {a : U} (ha : a ∈ M) (v : List U) (hv : ∀ t ∈ v, t ∈ M)
    (φ : Formula) (hs : φ.Scoped (v.length + 1)) :
    ∃ b ∈ M, ∀ t, t ∈ b ↔ t ∈ a ∧ φ.eval M (t::v) := by
  obtain ⟨b,hb,e⟩ := Z.separation a ha v hv φ hs
  refine ⟨b,hb,fun t => (e t).trans (and_congr_right fun ht => ?_)⟩
  exact Z.truth (by simp [Z.transitive ht ha]; exact hv) hs

end TransitiveZF
end IU823
