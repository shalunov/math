import Names1639

/-! Any Boolean-valued identity set admits a dense family of pieces on
which its two class-two exponents are fixed. Only finitely many strict
drops are possible after the first positive value of either exponent. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

theorem stabilize_dvd (f : B → ℕ) (hf : ∀ x y, x ≤ y → f x ∣ f y)
    (p : B) (hp : ⊥ < p) :
    ∃ q : B, ⊥ < q ∧ q ≤ p ∧ ∀ r : B, ⊥ < r → r ≤ q → f r = f q := by
  classical
  let P (n : ℕ) := 0 < n ∧ ∃ q : B, ⊥ < q ∧ q ≤ p ∧ f q = n
  by_cases h : ∃ n, P n
  · obtain ⟨hn,q,hq,hqp,he⟩ := Nat.find_spec h
    refine ⟨q,hq,hqp,fun r hr hrq => ?_⟩
    have hd := hf r q hrq
    have hpos : 0 < f q := he.symm ▸ hn
    have hpr := Nat.pos_of_dvd_of_pos hd hpos
    exact le_antisymm (Nat.le_of_dvd hpos hd) (he.trans_le (Nat.find_min' h
      ⟨hpr,r,hr,hrq.trans hqp,rfl⟩))
  · have hz (q) (hq : ⊥ < q) (hqp : q ≤ p) : f q = 0 :=
      Nat.eq_zero_of_not_pos fun hn => h ⟨f q,hn,q,hq,hqp,rfl⟩
    exact ⟨p,hp,le_rfl,fun r hr hrp => (hz r hr hrp).trans (hz p hp le_rfl).symm⟩

def decided (q : B) (V : ℕ → B) : Set (GroupWord × GroupWord) :=
  {e | q ≤ V (equationCode e)}

theorem decreasing_gcd (T : Set (GroupWord × GroupWord) → Set ℕ)
    (ht : Monotone T) (V : ℕ → B) (r q : B) (hr : r ≤ q) :
    GroupLaws.gcd (T (decided r V)) ∣ GroupLaws.gcd (T (decided q V)) := by
  have h : decided q V ⊆ decided r V := fun _ h => hr.trans h
  apply ((GroupLaws.gcd_exists _).choose_spec _).mpr
  intro k hk
  exact ((GroupLaws.gcd_exists (T (decided r V))).choose_spec _).mp
    dvd_rfl k (ht h hk)

theorem stable_exponents (V : ℕ → B) (p : B) (hp : ⊥ < p) :
    ∃ q : B, ⊥ < q ∧ q ≤ p ∧ ∀ r : B, ⊥ < r → r ≤ q →
      GroupLaws.m (decided r V) = GroupLaws.m (decided q V) ∧
      GroupLaws.n (decided r V) = GroupLaws.n (decided q V) := by
  have hm : Monotone GroupLaws.powers := by
    rintro E F h k ⟨e,he,hk⟩
    exact ⟨e,h he,hk⟩
  have hn : Monotone GroupLaws.commPowers := by
    rintro E F h k ⟨e,he,hk⟩
    exact ⟨e,h he,hk⟩
  obtain ⟨q,hq,hqp,hqm⟩ := stabilize_dvd _ (decreasing_gcd _ hm V) p hp
  obtain ⟨s,hs,hsq,hsn⟩ := stabilize_dvd _ (decreasing_gcd _ hn V) q hq
  refine ⟨s,hs,hsq.trans hqp,fun r hr hrs => ?_⟩
  have he : GroupLaws.m (decided r V) = GroupLaws.m (decided s V) :=
    (hqm r hr (hrs.trans hsq)).trans (hqm s hs hsq).symm
  exact ⟨he,by rw [GroupLaws.n,GroupLaws.n,he,hsn r hr hrs]⟩
end IU1639
