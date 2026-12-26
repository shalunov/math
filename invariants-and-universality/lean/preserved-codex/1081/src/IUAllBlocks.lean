import IUAllAntichain
import IUAllRelations

/-!
# A simultaneous sequence of maximal antichains

At coordinate i the vertices are conditions that already decide some
value in k or have no refinement deciding such a value. This set is
dense. Compatibility gives an edge only within a single coordinate.
A maximal antichain for this relation yields all the rows at once.
-/

set_option autoImplicit false
noncomputable section
namespace IU1081
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional
open StreamOps

namespace Blocks

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies

variable {M : Z} (P : InternalForcing M) {k R : Z}

def Dec (k R i p : Z) : Prop := ∃ x ∈ k, pair x (pair i p) ∈ R

def Vertex (k R i p : Z) : Prop :=
  Dec k R i p ∨ ∀ q ∈ P.carrier, pair q p ∈ P.orderCode → ¬ Dec k R i q

def vertices (k R : Z) : Z := pairSep (Vertex P k R) ZFSet.omega P.carrier

def Compatible (p q : Z) : Prop :=
  ∃ r ∈ P.carrier, pair r p ∈ P.orderCode ∧ pair r q ∈ P.orderCode

def Adjacent (a b : Z) : Prop :=
  ∃ i ∈ ZFSet.omega, ∃ p ∈ P.carrier, ∃ q ∈ P.carrier,
    a = pair i p ∧ b = pair i q ∧ Compatible P p q

def decF (k R i p : Tm) : Fm :=
  Eb k fun x => pack x (pack i p) ∊ₘ R

def vertexF : Formula :=
  (decF (arg 5) (arg 6) (arg 1) (arg 0) ∨ₘ
    Ab (arg 4) fun q => pack q (arg 0) ∊ₘ arg 7 ⟹ₘ
      negation (decF (arg 5) (arg 6) (arg 1) q)) 0

def adjacentF : Formula :=
  (Eb (arg 5) fun i => Eb (arg 6) fun p => Eb (arg 6) fun q =>
    arg 1 ≐ₘ pack i p ∧ₘ arg 0 ≐ₘ pack i q ∧ₘ Eb (arg 6) fun r =>
      pack r p ∊ₘ arg 7 ∧ₘ pack r q ∊ₘ arg 7) 0

theorem vertices_mem (B : BoundedOps M) (hk : k ∈ M) (hr : R ∈ M) :
    vertices P k R ∈ M :=
  rel B B.infinity P.carrier_mem [k, R, P.orderCode] (by simp [hk, hr, P.order_mem])
    vertexF (by decide) (Vertex P k R) (fun _ _ _ => Iff.rfl)

theorem adjacent_mem (B : BoundedOps M) {D : Z} (hd : D ∈ M) :
    pairSep (Adjacent P) D D ∈ M :=
  rel B hd hd [ZFSet.omega, P.carrier, P.orderCode]
    (by simp [B.infinity, P.carrier_mem, P.order_mem]) adjacentF (by decide)
    (Adjacent P) (fun _ _ _ => Iff.rfl)

theorem dense (k R i : Z) {p : Z} (hp : p ∈ P.carrier) :
    ∃ q ∈ P.carrier, pair q p ∈ P.orderCode ∧ Vertex P k R i q := by
  by_cases h : ∃ q ∈ P.carrier, pair q p ∈ P.orderCode ∧ Dec k R i q
  · obtain ⟨q, hq, e, d⟩ := h
    exact ⟨q, hq, e, .inl d⟩
  · exact ⟨p, hp, P.refl ⟨p, hp⟩, .inr fun q hq e d => h ⟨q, hq, e, d⟩⟩

theorem adjacent_refl {a : Z} (h : a ∈ vertices P k R) : Adjacent P a a := by
  obtain ⟨i, hi, p, hp, rfl, _⟩ := mem_pairSep.mp h
  exact ⟨i, hi, p, hp, p, hp, rfl, rfl, p, hp, P.refl ⟨p, hp⟩, P.refl ⟨p, hp⟩⟩

theorem adjacent_symm {a b : Z} (h : Adjacent P a b) : Adjacent P b a := by
  obtain ⟨i, hi, p, hp, q, hq, rfl, rfl, r, hr, ep, eq⟩ := h
  exact ⟨i, hi, q, hq, p, hp, rfl, rfl, r, hr, eq, ep⟩

theorem independent {A : Z} (sub : A ⊆ vertices P k R)
    (ind : ∀ x ∈ A, ∀ y ∈ A,
      pair x y ∈ pairSep (Adjacent P) (vertices P k R) (vertices P k R) → x = y)
    {i p q : Z} (hi : i ∈ ZFSet.omega) (hp : p ∈ P.carrier) (hq : q ∈ P.carrier)
    (ap : pair i p ∈ A) (aq : pair i q ∈ A) (c : Compatible P p q) : p = q := by
  have e := ind _ ap _ aq ((mem_rel (sub ap) (sub aq)).mpr
    ⟨i, hi, p, hp, q, hq, rfl, rfl, c⟩)
  exact (pair_inj.mp e).2

theorem cover {A : Z} (sub : A ⊆ vertices P k R)
    (hit : ∀ x ∈ vertices P k R, ∃ y ∈ A,
      pair x y ∈ pairSep (Adjacent P) (vertices P k R) (vertices P k R))
    {i p : Z} (hi : i ∈ ZFSet.omega) (hp : p ∈ P.carrier) (v : Vertex P k R i p) :
    ∃ q ∈ P.carrier, pair i q ∈ A ∧ Vertex P k R i q ∧ Compatible P p q := by
  have h : pair i p ∈ vertices P k R := (mem_rel hi hp).mpr v
  obtain ⟨b, hb, e⟩ := hit _ h
  obtain ⟨j, _, a, _, q, hq, eq, rfl, c⟩ := (mem_rel h (sub hb)).mp e
  obtain ⟨rfl, rfl⟩ := pair_inj.mp eq
  exact ⟨q, hq, hb, (mem_rel hi hq).mp (sub hb), c⟩

end Blocks

theorem blocks {M k R : Z} (P : InternalForcing M) (hM : ModelsGround M)
    (B : BoundedOps M) (hw : wellOrderAxiom.Realize M []) (hk : k ∈ M) (hr : R ∈ M)
    (mono : ∀ x ∈ k, ∀ i ∈ ZFSet.omega, ∀ p ∈ P.carrier, ∀ q ∈ P.carrier,
      pair q p ∈ P.orderCode → pair x (pair i p) ∈ R → pair x (pair i q) ∈ R) :
    ∃ A ∈ M, (∀ i ∈ ZFSet.omega, ∃ D ∈ M, D ⊆ P.carrier ∧
      (∀ p ∈ P.carrier, p ∈ D ↔ pair i p ∈ A) ∧
      (∀ p ∈ D, ∀ q ∈ D, ∀ r ∈ P.carrier,
        pair r p ∈ P.orderCode → pair r q ∈ P.orderCode → p = q) ∧
      ∀ p ∈ P.carrier, ∃ q ∈ D, ∃ r ∈ P.carrier,
        pair r p ∈ P.orderCode ∧ pair r q ∈ P.orderCode) ∧
      ∀ i ∈ ZFSet.omega, ∀ p ∈ P.carrier, (∃ x ∈ k, pair x (pair i p) ∈ R) →
        ∃ q ∈ P.carrier, pair i q ∈ A ∧ (∃ y ∈ k, pair y (pair i q) ∈ R) ∧
          ∃ r ∈ P.carrier, pair r p ∈ P.orderCode ∧ pair r q ∈ P.orderCode := by
  have hd := Blocks.vertices_mem P B hk hr
  have hc := Blocks.adjacent_mem P B hd
  obtain ⟨A, ha, sub, ind, hit⟩ := maximal_of_bounded P hM B hw hd hc
    (fun _ h => (mem_rel h h).mpr (Blocks.adjacent_refl P h))
    (fun _ h _ h' e => (mem_rel h' h).mpr (Blocks.adjacent_symm P ((mem_rel h h').mp e)))
  refine ⟨A, ha, ?_, ?_⟩
  · intro i hi
    let D := ZFSet.sep (fun p => pair i p ∈ A) P.carrier
    have hD : D ∈ M := B.transfer (.mem (.pair (.var 1) (.var 0)) (.var 2))
      (by decide) [i, A] (by simp [P.down B.infinity hi, ha]) P.carrier_mem _
      (fun _ _ => Iff.rfl)
    refine ⟨D, hD, fun _ h => (mem_sep.mp h).1, ?_, ?_, ?_⟩
    · intro p hp
      exact mem_sep.trans (and_iff_right hp)
    · intro p hp q hq r hrc rp rq
      obtain ⟨hpc, ap⟩ := mem_sep.mp hp
      obtain ⟨hqc, aq⟩ := mem_sep.mp hq
      exact Blocks.independent P sub ind hi hpc hqc ap aq ⟨r, hrc, rp, rq⟩
    · intro p hp
      obtain ⟨s, hs, sp, v⟩ := Blocks.dense P k R i hp
      obtain ⟨q, hq, aq, _, r, hrc, rs, rq⟩ := Blocks.cover P sub hit hi hs v
      have rp := P.trans (p := ⟨r, hrc⟩) (q := ⟨s, hs⟩) (r := ⟨p, hp⟩) rs sp
      exact ⟨q, mem_sep.mpr ⟨hq, aq⟩, r, hrc, rp, rq⟩
  · rintro i hi p hp ⟨x, hx, ex⟩
    obtain ⟨q, hq, aq, v, r, hrc, rp, rq⟩ := Blocks.cover P sub hit hi hp (.inl ⟨x, hx, ex⟩)
    refine ⟨q, hq, aq, ?_, r, hrc, rp, rq⟩
    rcases v with d | no
    · exact d
    · exact (no r hrc rq ⟨x, hx, mono x hx i hi p hp r hrc rp ex⟩).elim

end IU1081
