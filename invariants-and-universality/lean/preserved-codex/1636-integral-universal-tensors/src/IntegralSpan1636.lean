import LocalSections1636

/-! A finite word only uses generators that are available together.
Membership in the span is a join over such words and their domains. -/
noncomputable section
namespace IU.Model1636.Integral
open Cardinal IU1631 IU1632 IU1645
open scoped Classical
abbrev Word (J : Type) := J →₀ ℤ
abbrev Permits (A J : Type) := Set (J × A)
variable {A M J : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] {p q : A}
  {x y : M} {u v : Word J} {s : Permits A J}

def active (s : Permits A J) (p : A) (u : Word J) : Prop :=
  ∀ j ∈ u.support, ∃ r, (j,r) ∈ s ∧ p ≤ r

theorem active.down (h : active s p u) (hq : q ≤ p) : active s q u := by
  intro i hi
  obtain ⟨r,hr,hpr⟩ := h i hi
  exact ⟨r,hr,hq.trans hpr⟩

theorem active.sub (hu : active s p u) (hv : active s p v) : active s p (u - v) :=
  fun i hi => (Finset.mem_union.mp (Finsupp.support_sub hi)).elim (hu i) (hv i)

theorem active.single {i : J} (hi : (i,p) ∈ s) (k : ℤ) : active s p (Finsupp.single i k) := by
  intro j hj
  have he : j = i := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
  subst j
  exact ⟨p,hi,le_rfl⟩

def eval (g : J → M) := Finsupp.linearCombination ℤ g

theorem eval_one (g : J → M) (i : J) (k : ℤ) : eval g (Finsupp.single i k) = k • g i :=
  Finsupp.linearCombination_single _ _ _

theorem Action.eq_down (R : Action A M) (hq : q ≤ p) (h : R.cut p x = R.cut p y) :
    R.cut q x = R.cut q y := by rw [← R.down hq x,h,R.down hq]

theorem local_order {a b : A}
    (h : ∀ p : A, ⊥ < p → p ≤ a → ∃ q : A, ⊥ < q ∧ q ≤ p ∧ q ≤ b) : a ≤ b := by
  apply disjoint_compl_right_iff.mp
  apply disjoint_iff_inf_le.mpr
  by_contra hn
  obtain ⟨q,hq,hqp,hb⟩ := h _ (bot_lt_iff_ne_bot.mpr (ne_of_not_le hn)) inf_le_left
  exact hq.not_ge ((le_inf hb (hqp.trans inf_le_right)).trans inf_compl_eq_bot.le)

theorem ultra_order {a b : A} (h : ∀ U : Ultra A, U.holds a → U.holds b) : a ≤ b := by
  refine local_order fun p hp hpa => ?_
  obtain ⟨U,hu⟩ := Ultra.through hp
  have hm := U.meet hu (h U (U.up hpa hu))
  exact ⟨_,bot_lt_iff_ne_bot.mpr (fun he => U.bot (he ▸ hm)),inf_le_left,inf_le_right⟩

namespace Action
variable (R : Action A M) (g : J → M)
def seen (s : Permits A J) (x : M) : A :=
  ⨆ p : {p : A // ∃ u, active s p u ∧ R.cut p x = R.cut p (eval g u)}, p.val

theorem observe (ha : active s p u) (he : R.cut p x = R.cut p (eval g u)) :
    p ≤ R.seen g s x := le_iSup_of_le ⟨p,u,ha,he⟩ le_rfl

theorem read (hp : ⊥ < p) (hx : p ≤ R.seen g s x) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ u, active s q u ∧ R.cut q x = R.cut q (eval g u) := by
  obtain ⟨q,hq,hqp,⟨r,u,ha,he⟩,hqr⟩ := Hosts.pick hp hx
  exact ⟨q,hq,hqp,u,ha.down hqr,R.eq_down hqr he⟩

theorem seen_zero (s : Permits A J) : R.seen g s 0 = ⊤ :=
  top_unique (R.observe g (u := 0) (fun i hi => by simp at hi) (by simp))

theorem seen_sub (s : Permits A J) (x y : M) :
    R.seen g s x ⊓ R.seen g s y ≤ R.seen g s (x - y) := by
  refine local_order fun p hp h => ?_
  obtain ⟨q,hq,hqp,u,hu,he⟩ := R.read g hp (h.trans inf_le_left)
  obtain ⟨r,hr,hrq,v,hv,hf⟩ := R.read g hq (hqp.trans (h.trans inf_le_right))
  exact ⟨r,hr,hrq.trans hqp,R.observe g ((hu.down hrq).sub hv) (by
    rw [map_sub,map_sub,map_sub,R.eq_down hrq he,hf])⟩

theorem seen_eq (s : Permits A J) (he : R.cut p x = R.cut p y) :
    p ⊓ R.seen g s x ≤ R.seen g s y := by
  refine local_order fun b hb hl => ?_
  obtain ⟨r,hr,hrb,u,hu,he'⟩ := R.read g hb (hl.trans inf_le_right)
  exact ⟨r,hr,hrb,R.observe g hu ((R.eq_down (hrb.trans (hl.trans inf_le_left)) he.symm).trans he')⟩

def sub (s : Permits A J) (U : Ultra A) : AddSubgroup M where
  carrier := {x | U.holds (R.seen g s x)}
  zero_mem' := by simp only [Set.mem_ofPred_eq, R.seen_zero, U.top]
  add_mem' := by
    intro x y hx hy
    have h := U.up (R.seen_sub g s x (0-y))
      (U.meet hx (U.up (R.seen_sub g s 0 y) (U.meet ((R.seen_zero g s).symm ▸ U.top) hy)))
    simpa only [Set.mem_ofPred_eq,zero_sub,sub_neg_eq_add] using h
  neg_mem' := by
    intro x hx
    simpa only [Set.mem_ofPred_eq,zero_sub] using U.up (R.seen_sub g s 0 x)
      (U.meet ((R.seen_zero g s).symm ▸ U.top) hx)

abbrev fiber (s : Permits A J) (U : Ultra A) := M ⧸ R.sub g s U
def proj (s : Permits A J) (U : Ultra A) : M →+ R.fiber g s U :=
  QuotientAddGroup.mk' _

theorem projected (s : Permits A J) (U : Ultra A) (x : M) :
    R.proj g s U x = 0 ↔ U.holds (R.seen g s x) :=
  QuotientAddGroup.eq_zero_iff x

theorem proj_eq (s : Permits A J) (U : Ultra A) (hp : U.holds p)
    (he : R.cut p x = R.cut p y) : R.proj g s U x = R.proj g s U y := by
  rw [← sub_eq_zero,← map_sub,R.projected]
  exact U.up (R.observe g (u := 0) (fun _ hi => by simp at hi)
    (by rw [map_sub,he,sub_self,map_zero,map_zero])) hp

theorem proj_word (U : Ultra A) (hp : U.holds p) (ha : active s p u) :
    R.proj g s U (eval g u) = 0 :=
  (R.projected g s U _).mpr (U.up (R.observe g ha rfl) hp)

end Action
end IU.Model1636.Integral
