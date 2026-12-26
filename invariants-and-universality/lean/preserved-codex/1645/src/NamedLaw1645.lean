import Ambient1645
import NamedGroup1645

/-! The group of named sections satisfies the host laws. In a statement
about the derived subgroup each finite word is read on its own Boolean
piece. We only apply the evaluation map to finite intersections and unions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.Palette
open Cardinal IU1631 IU1632
open scoped Classical commutatorElement
universe u
variable {B D X : Type u} [CompleteBooleanAlgebra B] [Group X] {κ : Cardinal.{u}}
  {c : Palette B D X κ} {q : B} {x y : Val B κ} {s t : D → X}

theorem Track.comm (hx : c.Track q x s) (hy : c.Track q y t) (h : c.Closed) :
    c.Track q (c.group.comm x y) (fun d => ⁅s d,t d⁆) :=
  ((hx.mul hy h).mul (hx.inv h) h).mul (hy.inv h) h

theorem Track.power (hx : c.Track q x s) (h : c.Closed) (n : ℕ) :
    c.Track q (c.group.power x n) (s ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact h.unit
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hx h

namespace Closed
variable (h : c.Closed)
include h

theorem classTwo (ht : GroundTwo X) : c.group.classTwo ⊤ := by
  intro q _ x y z hx hy hz
  have tc := (c.track hx).comm (c.track hy) h
  have tz := c.track hz
  exact (tc.mul tz h).same (tz.mul tc h) (fun d => ht _ _ _)

theorem exponent {n : ℕ} (he : ∀ z : X, z ^ n = 1) : c.group.exponent ⊤ n := by
  intro q _ x hx
  exact ((c.track hx).power h n).same h.unit fun d => he (c.decode x d)

theorem word (l : List (Val B κ × Val B κ))
    (hl : ∀ z ∈ l, c.group.has q z.1 ∧ c.group.has q z.2) :
    ∃ s : D → X, c.Track q (c.group.word l) s ∧ ∀ d, s d ∈ commutator X := by
  induction l with
  | nil => exact ⟨_,h.unit,fun _ => (commutator X).one_mem⟩
  | cons z l ih =>
    obtain ⟨hx,hy⟩ := hl z List.mem_cons_self
    obtain ⟨s,ts,hs⟩ := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
    have tc := (c.track hx).comm (c.track hy) h
    refine ⟨_,tc.mul ts h,fun d => (commutator X).mul_mem ?_ (hs d)⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem derived (hx : c.group.derived q x) :
    q ≤ c.v.run {d | c.decode x d ∈ commutator X} := by
  let b := c.v.run {d | c.decode x d ∈ commutator X}
  by_contra hn
  have ht : ⊥ < q ⊓ bᶜ := bot_lt_iff_ne_bot.mpr (fun e =>
    hn (disjoint_compl_right_iff.mp (disjoint_iff.mpr e)))
  obtain ⟨p,hp,hp',l,hl,he⟩ := hx.2 _ inf_le_left ht
  obtain ⟨s,ts,hs⟩ := h.word l hl
  have hw := c.v.trans (he.trans (c.decode_congr _ _)) ts.eq
  have hm : p ≤ b := hw.trans (c.v.mono fun d hd =>
    show c.decode x d ∈ commutator X from (show c.decode x d = s d from hd).symm ▸ hs d)
  exact hp'.not_ge ((le_inf hm (hp.trans inf_le_right)).trans inf_compl_eq_bot.le)

theorem derivedExponent {n : ℕ} (he : ∀ z : X, z ∈ commutator X → z ^ n = 1) :
    c.group.derivedExponent ⊤ n := by
  intro q _ x hx
  refine ((c.track hx.1).power h n).le h.unit ?_
  exact (h.derived hx).trans (c.v.mono fun d hd => he (c.decode x d) hd)

theorem smallDerived (hs : ∀ x y : X, x ∈ commutator X → y ∈ commutator X →
    x = 1 ∨ y = 1 ∨ x = y) : c.group.smallDerived ⊤ := by
  intro q _ x y hx hy
  let A := {d | c.decode x d = 1}
  let C := {d | c.decode y d = 1}
  let E := {d | c.decode x d = c.decode y d}
  have ht : q ≤ c.v.run (A ∪ C ∪ E) := by
    refine (le_inf (h.derived hx) (h.derived hy)).trans ((c.v.meet _ _).trans ?_)
    exact c.v.mono fun d hd => or_assoc.mpr (hs _ _ hd.1 hd.2)
  have hm := ht.trans ((c.v.join _ _).trans (sup_le_sup (c.v.join _ _) le_rfl))
  apply (le_inf le_rfl hm).trans
  rw [inf_sup_left, inf_sup_left]
  exact sup_le_sup (sup_le_sup ((c.track hx.1).cut h.unit) ((c.track hy.1).cut h.unit))
    ((c.track hx.1).cut (c.track hy.1))

theorem holds {L : Law} (law : GroundLaw L X) : L.holds ⊤ c.group := by
  refine ⟨h.laws,?_⟩
  cases L with
  | two => exact h.classTwo law
  | exponent _ _ => exact ⟨h.classTwo law.1,h.exponent law.2⟩
  | derived _ _ => exact ⟨h.classTwo law.1,h.derivedExponent law.2⟩
  | small _ => exact ⟨h.smallDerived law.1,fun hb => h.exponent (law.2 hb)⟩

end Closed
end IU1645.Palette
end

#print axioms IU1645.Palette.Closed.derived
#print axioms IU1645.Palette.Closed.holds
