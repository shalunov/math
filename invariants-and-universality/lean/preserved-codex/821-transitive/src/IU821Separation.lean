import IU821Model

/-! Compositional certificates for formulas of the public membership language.
There is no quantification over arbitrary external predicates in Separation. -/
noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet

variable {M : Z}

abbrev Elem (M : Z) := {x : Z // x ∈ M}

structure Context (M : Z) where
  Space : Type 1
  arity : ℕ
  env : Space → List Z

namespace Context

def more (C : Context M) : Context M :=
  ⟨Elem M × C.Space, C.arity + 1, fun a => a.1.val :: C.env a.2⟩

def root (M : Z) (v : List Z) : Context M :=
  ⟨ULift.{1} Unit, v.length, fun _ => v⟩

variable {C : Context M}

def Reads (C : Context M) (f : C.Space → Z) : Prop :=
  ∃ t : Term, t.Scoped C.arity ∧
    ∀ a : C.Space, f a ∈ M ∧ ∀ x ∈ M, t.Denotes M (C.env a) x ↔ x = f a

def Expresses (C : Context M) (p : C.Space → Prop) : Prop :=
  ∃ φ : Formula, φ.Scoped C.arity ∧
    ∀ a : C.Space, φ.Realize M (C.env a) ↔ p a

theorem read {f : C.Space → Z} (i : ℕ) (bound : i < C.arity)
    (e : ∀ a, (C.env a)[i]? = some (f a)) (h : ∀ a, f a ∈ M) : C.Reads f := by
  refine ⟨.var i, ?_, fun a => ⟨h a, fun x _ => ?_⟩⟩
  · simpa [Term.Scoped]
  · simp only [Term.Denotes, e, Option.some.injEq, eq_comm]

theorem here (C : Context M) : C.more.Reads (fun a => a.1.val) :=
  read 0 (Nat.zero_lt_succ _) (fun _ => rfl) (fun a => a.1.property)

theorem param {v : List Z} {x : Z} (hx : x ∈ M) (i : ℕ)
    (hi : i < v.length) (e : v[i]? = some x) :
    (root M v).Reads (fun _ => x) :=
  read i hi (fun _ => e) (fun _ => hx)

private def up : Term → Term
  | .var i => .var (i + 1)
  | .pair a b => .pair (up a) (up b)

private theorem up_scoped (t : Term) (n : ℕ) :
    (up t).Scoped (n+1) = t.Scoped n := by
  induction t with
  | var i => simp [up, Term.Scoped]
  | pair a b i j => simp [up, Term.Scoped, i, j]

private theorem up_denotes (t : Term) (w x : Z) (v : List Z) :
    (up t).Denotes M (w :: v) x ↔ t.Denotes M v x := by
  induction t generalizing x with
  | var i => simp [up, Term.Denotes]
  | pair a b i j => simp only [up, Term.Denotes, i, j]

theorem Reads.lift {f : C.Space → Z} (h : C.Reads f) :
    C.more.Reads (fun a => f a.2) := by
  obtain ⟨t, ht, p⟩ := h
  refine ⟨up t, (up_scoped t C.arity).trans ht, fun a => ⟨(p a.2).1, fun x hx => ?_⟩⟩
  exact (up_denotes _ _ _ _).trans ((p a.2).2 _ hx)

theorem Reads.opair {f g : C.Space → Z} (hf : C.Reads f) (hg : C.Reads g)
    (z : ZFModel M) : C.Reads (fun a => pair (f a) (g a)) := by
  obtain ⟨s, hs, p⟩ := hf
  obtain ⟨t, ht, q⟩ := hg
  refine ⟨.pair s t, Bool.and_eq_true_iff.mpr ⟨hs, ht⟩, fun a =>
    ⟨z.ground.pair (p a).1 (q a).1, fun x hx => ?_⟩⟩
  rw [Term.Denotes]
  constructor
  · rintro ⟨u,hu,w,hw,eu,ew,o⟩
    rw [((p a).2 u hu).mp eu, ((q a).2 w hw).mp ew] at o
    exact (BaseFormula.ordered_iff z.emptyOrder hx).mp o
  · intro h
    exact ⟨_,(p a).1,_,(q a).1,((p a).2 _ (p a).1).mpr rfl,
      ((q a).2 _ (q a).1).mpr rfl,(BaseFormula.ordered_iff z.emptyOrder hx).mpr h⟩

theorem Reads.mem {f g : C.Space → Z} (hf : C.Reads f) (hg : C.Reads g) :
    C.Expresses (fun a => f a ∈ g a) := by
  obtain ⟨s, hs, p⟩ := hf
  obtain ⟨t, ht, q⟩ := hg
  refine ⟨.mem s t, Bool.and_eq_true_iff.mpr ⟨hs, ht⟩, fun a => ?_⟩
  rw [Formula.Realize]
  constructor
  · rintro ⟨u,hu,w,hw,eu,ew,o⟩
    rwa [((p a).2 u hu).mp eu, ((q a).2 w hw).mp ew] at o
  · intro h
    exact ⟨_,(p a).1,_,(q a).1,((p a).2 _ (p a).1).mpr rfl,
      ((q a).2 _ (q a).1).mpr rfl,h⟩

theorem Reads.eq {f g : C.Space → Z} (hf : C.Reads f) (hg : C.Reads g) :
    C.Expresses (fun a => f a = g a) := by
  obtain ⟨s, hs, p⟩ := hf
  obtain ⟨t, ht, q⟩ := hg
  refine ⟨.eq s t, Bool.and_eq_true_iff.mpr ⟨hs, ht⟩, fun a => ?_⟩
  rw [Formula.Realize]
  constructor
  · rintro ⟨u,hu,w,hw,eu,ew,o⟩
    rwa [((p a).2 u hu).mp eu, ((q a).2 w hw).mp ew] at o
  · intro h
    exact ⟨_,(p a).1,_,(q a).1,((p a).2 _ (p a).1).mpr rfl,
      ((q a).2 _ (q a).1).mpr rfl,h⟩

variable {p q : C.Space → Prop}

theorem Expresses.congr (h : C.Expresses p) (e : ∀ a, p a ↔ q a) : C.Expresses q := by
  obtain ⟨s, hs, spec⟩ := h
  exact ⟨s, hs, fun a => (spec a).trans (e a)⟩

theorem Expresses.neg (h : C.Expresses p) : C.Expresses (fun a => ¬ p a) := by
  obtain ⟨s, hs, spec⟩ := h
  exact ⟨.neg s, hs, fun a => by rw [Formula.Realize, spec]⟩

theorem Expresses.conj (h : C.Expresses p) (k : C.Expresses q) :
    C.Expresses (fun a => p a ∧ q a) := by
  obtain ⟨s, hs, r⟩ := h
  obtain ⟨t, ht, u⟩ := k
  exact ⟨.conj s t, Bool.and_eq_true_iff.mpr ⟨hs,ht⟩, fun a => by rw [Formula.Realize, r, u]⟩

theorem Expresses.disj (h : C.Expresses p) (k : C.Expresses q) :
    C.Expresses (fun a => p a ∨ q a) := by
  obtain ⟨s, hs, r⟩ := h
  obtain ⟨t, ht, u⟩ := k
  exact ⟨.disj s t, Bool.and_eq_true_iff.mpr ⟨hs,ht⟩, fun a => by rw [Formula.Realize, r, u]⟩

theorem Expresses.imp (h : C.Expresses p) (k : C.Expresses q) :
    C.Expresses (fun a => p a → q a) := by
  obtain ⟨s, hs, r⟩ := h
  obtain ⟨t, ht, u⟩ := k
  exact ⟨.imp s t, Bool.and_eq_true_iff.mpr ⟨hs,ht⟩, fun a => by rw [Formula.Realize, r, u]⟩

theorem Expresses.iff (h : C.Expresses p) (k : C.Expresses q) :
    C.Expresses (fun a => p a ↔ q a) := by
  obtain ⟨s, hs, r⟩ := h
  obtain ⟨t, ht, u⟩ := k
  exact ⟨.iff s t, Bool.and_eq_true_iff.mpr ⟨hs,ht⟩, fun a => by rw [Formula.Realize, r, u]⟩

theorem existsIn {P : C.Space → Z → Prop}
    (h : C.more.Expresses (fun a => P a.2 a.1.val)) :
    C.Expresses (fun a => ∃ x ∈ M, P a x) := by
  obtain ⟨s, hs, p⟩ := h
  refine ⟨.ex s,hs,fun a => ?_⟩
  rw [Formula.Realize]
  exact exists_congr fun x => and_congr_right fun hx => p (⟨x,hx⟩,a)

theorem allIn {P : C.Space → Z → Prop}
    (h : C.more.Expresses (fun a => P a.2 a.1.val)) :
    C.Expresses (fun a => ∀ x ∈ M, P a x) := by
  obtain ⟨s, hs, p⟩ := h
  refine ⟨.all s,hs,fun a => ?_⟩
  rw [Formula.Realize]
  exact forall_congr' fun x => imp_congr_ctx Iff.rfl fun hx => p (⟨x,hx⟩,a)

end Context

open Context

theorem ZFModel.separate (z : ZFModel M) {a : Z} (ha : a ∈ M) (v : List Z)
    (hv : ∀ x ∈ v, x ∈ M) (P : Z → Prop)
    (h : (root M v).more.Expresses (fun i => P i.1.val)) :
    ZFSet.sep P a ∈ M := by
  obtain ⟨φ, hs, spec⟩ := h
  obtain ⟨b,hb,eq⟩ := z.separation a ha v hv φ hs
  suffices ZFSet.sep P a = b by rwa [this]
  refine ZFSet.ext fun x => ?_
  rw [mem_sep]
  by_cases hx : x ∈ M
  · rw [eq _ hx]
    exact and_congr_right fun _ => (spec (⟨x,hx⟩,⟨()⟩)).symm
  · exact ⟨fun e => (hx (z.down ha e.1)).elim,fun e => (hx (z.down hb e)).elim⟩

theorem ZFModel.replace (z : ZFModel M) {a : Z} (ha : a ∈ M) (v : List Z)
    (hv : ∀ x ∈ v, x ∈ M) (P : Z → Z → Prop)
    (h : (root M v).more.more.Expresses (fun i => P i.2.1.val i.1.val))
    (uniq : ∀ x ∈ a, ∃! y, y ∈ M ∧ P x y) :
    ∃ b ∈ M, ∀ y ∈ M, y ∈ b ↔ ∃ x ∈ a, P x y := by
  obtain ⟨φ, hs, spec⟩ := h
  have iffP (x : Z) (hx : x ∈ a) (y : Z) (hy : y ∈ M) :
      φ.Realize M (y::x::v) ↔ P x y := spec (⟨y,hy⟩,⟨x,z.down ha hx⟩,⟨()⟩)
  obtain ⟨b,hb,eq⟩ := z.replacement a ha v hv φ hs (by
    intro x hx
    simpa only [show (fun y => y ∈ M ∧ φ.Realize M (y::x::v)) =
        (fun y => y ∈ M ∧ P x y) from
          funext fun y => propext (and_congr_right (iffP x hx y))] using uniq x hx)
  refine ⟨b,hb,fun y hy => (eq y hy).trans ?_⟩
  exact exists_congr fun x => and_congr_right fun hx => iffP x hx y hy

end IU821Internal
