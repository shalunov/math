import CohenModel

/-! An external generic filter over a countable ground model. -/
set_option autoImplicit false
set_option warningAsError true

namespace IU16410
universe u
variable {M : ZFCModel.{u}}

def CountableModel (N : ZFCModel.{u}) : Prop :=
  ∃ e : Nat → N.obj, ∀ x, ∃ n, e n = x

structure GenericFilter (N : ZFCModel.{u}) where
  holds : N.obj → Prop
  condition : ∀ p, holds p → N.AddCondition p
  nonempty : ∃ p, holds p
  weaker : ∀ p q, holds p → N.AddCondition q → N.sub q p → holds q
  directed : ∀ p q, holds p → holds q → ∃ r, holds r ∧ N.sub p r ∧ N.sub q r
  meets : ∀ D, N.Dense D → ∃ p, N.mem p D ∧ holds p

theorem empty_condition (N : ZFCModel.{u}) : N.AddCondition N.empty := by
  have h (x) := N.laws.empty_spec x
  refine ⟨⟨N.empty, N.laws.infinity.1.1, N.empty, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact fun x hx => False.elim (h x hx)
  · exact fun x hx => False.elim (h x hx)
  · exact fun x _ hx => False.elim (h x hx)
  · exact fun x hx => False.elim (h x hx)
  · exact fun x hx => False.elim (h x hx)
  · exact fun _ _ _ _ hb => False.elim (h _ hb)

/-- Meet the nth internal dense set at the next step. -/
theorem generic_exists (hc : CountableModel M) : Nonempty (GenericFilter M) := by
  classical
  obtain ⟨e, he⟩ := hc
  let P := {p : M.obj // M.AddCondition p}
  have step (n : Nat) (p : P) :
      ∃ q : P, M.sub p.val q.val ∧ (M.Dense (e n) → M.mem q.val (e n)) := by
    by_cases h : M.Dense (e n)
    · obtain ⟨q, hq, sub⟩ := h.2 p.val p.property
      exact ⟨⟨q, h.1 q hq⟩, sub, fun _ => hq⟩
    · exact ⟨p, fun _ h' => h', fun hd => False.elim (h hd)⟩
  let seq : Nat → P := Nat.rec ⟨M.empty, empty_condition M⟩
    (fun n p => Classical.choose (step n p))
  have next (n : Nat) : M.sub (seq n).val (seq (n+1)).val ∧
      (M.Dense (e n) → M.mem (seq (n+1)).val (e n)) :=
    Classical.choose_spec (step n (seq n))
  have mono {n m : Nat} (le : n ≤ m) : M.sub (seq n).val (seq m).val := by
    induction le with
    | refl => exact fun _ h => h
    | @step m _ ih => exact fun z h => (next m).1 z (ih z h)
  let F : M.obj → Prop := fun p => M.AddCondition p ∧ ∃ n, M.sub p (seq n).val
  have inF (n) : F (seq n).val := ⟨(seq n).property, n, fun _ h => h⟩
  refine ⟨⟨F, fun _ h => h.1, ⟨_, inF 0⟩, ?_, ?_, ?_⟩⟩
  · intro p q hp hq sub
    obtain ⟨i, hi⟩ := hp.2
    exact ⟨hq, i, fun z hz => hi z (sub z hz)⟩
  · intro p q hp hq
    obtain ⟨i, hi⟩ := hp.2
    obtain ⟨j, hj⟩ := hq.2
    exact ⟨_, inF (max i j), fun z hz => mono (Nat.le_max_left i j) z (hi z hz),
      fun z hz => mono (Nat.le_max_right i j) z (hj z hz)⟩
  · intro D hD
    obtain ⟨i, rfl⟩ := he D
    exact ⟨_, (next i).2 hD, inF (i+1)⟩

/-- Relative consistency of GCH and downward Löwenheim–Skolem. -/
def GCHPreparation : Prop :=
  ∀ _ : ZFCModel.{0}, ∃ V : ZFCModel.{0}, CountableModel V ∧ V.GCH

/-- The extension must use the very filter just constructed. -/
def ForcingConstruction : Prop :=
  ∀ (V : ZFCModel.{0}), CountableModel V → V.GCH → ∀ F : GenericFilter V,
    ∃ (E : CohenExtension.{0}) (eq : V = E.ground),
      ∀ p, F.holds p ↔ E.extension.mem (E.includeGround (eq ▸ p)) E.generic

theorem make_extension (prep : GCHPreparation) (forcing : ForcingConstruction)
    (h : ConZFC) : Nonempty CohenExtension.{0} := by
  obtain ⟨V, hc, hg⟩ := prep (Classical.choice h)
  obtain ⟨F⟩ := generic_exists hc
  obtain ⟨E, _, _⟩ := forcing V hc hg F
  exact ⟨E⟩

end IU16410

#print axioms IU16410.empty_condition
#print axioms IU16410.generic_exists
#print axioms IU16410.make_extension
