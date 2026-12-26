import ModCenter1639

/-! A Boolean equivalence on countable sequences, given by agreement on a tail locally. Products and inverses respect this equivalence. -/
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
variable {C : Type u} [CommGroup C] {G H : Type u} [Group G] [Group H]
    {m n : ℕ}

def eventually (D : EqValue B G) (x y : ℕ → G) := ⨆ N : ℕ, ⨅ l ≥ N, D.eq (x l) (y l)

variable {D : EqValue B G} {x y z w : ℕ → G}
theorem tail_intro {N : ℕ} (h : ∀ l ≥ N, p ≤ D.eq (x l) (y l)) :
    p ≤ eventually D x y := le_iSup_of_le N (le_iInf fun _ => le_iInf (h _))

theorem split_tail (h : p ≤ eventually D x y)
    (k : ∀ q, q ≤ p → ∀ N : ℕ, (∀ l ≥ N, q ≤ D.eq (x l) (y l)) → q ≤ r) : p ≤ r :=
  split_join h fun N q hq hv => k q hq N fun l hl =>
    hv.trans (iInf_le_of_le l (iInf_le _ hl))

theorem tail_two (h : p ≤ eventually D x y) (g : p ≤ eventually D z w)
    (k : ∀ q, q ≤ p → ∀ N : ℕ, (∀ l ≥ N, q ≤ D.eq (x l) (y l)) →
      (∀ l ≥ N, q ≤ D.eq (z l) (w l)) → q ≤ r) : p ≤ r :=
  split_tail h fun _ hq N hn => split_tail (hq.trans g) fun _ hu M hm =>
    k _ (hu.trans hq) (max N M) (fun l hl => hu.trans (hn l ((le_max_left _ _).trans hl)))
      (fun l hl => hm l ((le_max_right _ _).trans hl))

def tails (D : EqValue B G) : EqValue B (ℕ → G) where
  eq := eventually D
  refl _ := top_unique (tail_intro (N := 0) fun _ _ => same D _)
  symm _ _ := le_antisymm (split_tail le_rfl fun _ _ N h =>
    tail_intro (N := N) fun l hl => flipEq (h l hl)) (split_tail le_rfl fun _ _ N h =>
      tail_intro (N := N) fun l hl => flipEq (h l hl))
  trans _ _ _ := tail_two inf_le_left inf_le_right fun _ _ N h k =>
    tail_intro (N := N) fun l hl => joinEq (h l hl) (k l hl)
  mul _ _ _ _ := tail_two inf_le_left inf_le_right fun _ _ N h k =>
    tail_intro (N := N) fun l hl => mulEq (h l hl) (k l hl)
  inv _ _ := split_tail le_rfl fun _ _ N h =>
    tail_intro (N := N) fun l hl => invEq (h l hl)

theorem tails_constant {a b : G} :
    (tails D).eq (fun _ => a) (fun _ => b) = D.eq a b :=
  le_antisymm (split_tail le_rfl fun _ _ N h => h N le_rfl)
    (tail_intro (N := 0) fun _ _ => le_rfl)

theorem pi_bounds (hb : Bounds m n H) : Bounds m n (ℕ → H) := by
  constructor
  · intro x y z
    exact funext fun l => (hb.two (x l) (y l) (z l)).eq
  · intro x
    exact funext fun l => (Pi.pow_apply x m l).trans (hb.powers _)
  intro x y
  exact funext fun l => (Pi.pow_apply ⁅x,y⁆ n l).trans (hb.derived (x l) (y l))

end IU1639.NamedGroup.Middle
