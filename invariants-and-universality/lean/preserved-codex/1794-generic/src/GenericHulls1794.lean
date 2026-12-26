import FaceApplications1794
import FaceDecoders1794
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Countable ground fragments and actual filters. A statement on a club
of fragments is stable under adding any further countable list of
Skolem closure requirements. No assumption of a generic over V is used. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter
universe u
abbrev Entry := Σ α : Type (u+1), α
abbrev Hull := Set Entry.{u}
def code {α : Type (u+1)} (x : α) : Entry.{u} := ⟨α,x⟩
def small {α : Type u} (x : α) : Entry.{u} := code (ULift.up.{u+1} x)
def Own (M : Hull.{u}) {α : Type (u+1)} (x : α) := code x ∈ M
def Has (M : Hull.{u}) {α : Type u} (x : α) := small x ∈ M
theorem code_inj {α : Type (u+1)} : Function.Injective (@code.{u} α) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
theorem small_inj {α : Type u} : Function.Injective (@small.{u} α) :=
  fun _ _ h => congrArg ULift.down (code_inj h)

def club : Filter Hull.{u} where
  sets := {P | ∃ F : Hull → Hull, (∀ s, s.Countable → (F s).Countable) ∧
    ∀ t : ℕ → Hull, Monotone t → (∀ᶠ n in atTop, F (t n) ⊆ t (n+1)) → (⋃ n, t n) ∈ P}
  univ_sets := ⟨id,fun _ h => h,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨F,hF,h⟩ hsub
    exact ⟨F,hF,fun t hm hc => hsub (h t hm hc)⟩
  inter_sets := by
    rintro _ _ ⟨F,hF,h⟩ ⟨G,hG,k⟩
    exact ⟨fun s => F s ∪ G s,fun s hs => (hF s hs).union (hG s hs),
      fun t hm hc => ⟨h t hm (hc.mono fun _ a => Set.Subset.trans Set.subset_union_left a),
        k t hm (hc.mono fun _ a => Set.Subset.trans Set.subset_union_right a)⟩⟩

theorem cofinal {P : Hull.{u} → Prop} (h : ∀ᶠ M in club, P M)
    {s : Hull.{u}} (hs : s.Countable) : ∃ M : Hull, M.Countable ∧ s ⊆ M ∧ P M := by
  obtain ⟨F,hF,h⟩ := h
  let t : ℕ → Hull := Nat.rec s (fun _ a => a ∪ F a)
  have ht : Monotone t := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have hc (n : ℕ) : (t n).Countable := by
    induction n with
    | zero => exact hs
    | succ n ih => exact ih.union (hF _ ih)
  exact ⟨_, Set.countable_iUnion hc, Set.subset_iUnion t 0,
    h t ht (Eventually.of_forall fun _ => Set.subset_union_right)⟩

theorem includeCountable {s : Hull.{u}} (hs : s.Countable) :
    ∀ᶠ M in club, s ⊆ M := by
  refine ⟨fun _ => s,fun _ _ => hs,fun t _ hc => ?_⟩
  obtain ⟨n,hn⟩ := hc.exists
  exact Set.Subset.trans hn (Set.subset_iUnion t (n+1))

theorem own {α : Type (u+1)} (x : α) : ∀ᶠ M in club, Own M x :=
  (includeCountable (Set.countable_singleton (code x))).mono fun _ h => h rfl
theorem has {α : Type u} (x : α) : ∀ᶠ M in club, Has M x :=
  (includeCountable (Set.countable_singleton (small x))).mono fun _ h => h rfl

theorem each {α : Type u} [Countable α] (P : Hull.{u} → α → Prop)
    (h : ∀ x, ∀ᶠ M in club, P M x) : ∀ᶠ M in club, ∀ x, P M x := by
  change ∀ x, ∃ F : Hull → Hull, (∀ s, s.Countable → (F s).Countable) ∧
    ∀ t : ℕ → Hull, Monotone t → (∀ᶠ n in atTop, F (t n) ⊆ t (n+1)) → P (⋃ n, t n) x at h
  choose F hc ht using h
  exact ⟨fun s => ⋃ x, F x s,fun s hs => Set.countable_iUnion fun x => hc x s hs,
    fun t hm he x => ht x t hm (he.mono fun n a =>
      Set.Subset.trans (Set.subset_iUnion (fun y => F y (t n)) x) a)⟩

theorem diagonal {α : Type (u+1)} {P : Hull.{u} → α → Prop}
    (h : ∀ x, ∀ᶠ M in club, P M x) : ∀ᶠ M in club, ∀ x, Own M x → P M x := by
  change ∀ x, ∃ F : Hull → Hull, (∀ s, s.Countable → (F s).Countable) ∧
    ∀ t : ℕ → Hull, Monotone t → (∀ᶠ n in atTop, F (t n) ⊆ t (n+1)) → P (⋃ n, t n) x at h
  choose F hc ht using h
  refine ⟨fun s => ⋃ x ∈ code ⁻¹' s, F x s,fun s hs =>
    (hs.preimage code_inj).biUnion fun x _ => hc x s hs,fun t hm he x hx => ?_⟩
  obtain ⟨m,hmx⟩ := Set.mem_iUnion.mp hx
  apply ht x t hm
  filter_upwards [he, eventually_ge_atTop m] with n hn hmn
  exact Set.Subset.trans (Set.subset_iUnion₂_of_subset x (show code x ∈ t n from hm hmn hmx)
    (Set.Subset.refl _)) hn

theorem diagonalS {α : Type u} {P : Hull.{u} → α → Prop}
    (h : ∀ x, ∀ᶠ M in club, P M x) : ∀ᶠ M in club, ∀ x, Has M x → P M x :=
  (diagonal (P := fun M (a : ULift.{u+1} α) => P M a.down) (fun a => h a.down)).mono
    fun _ H x => H (ULift.up x)

variable {B : Type u} [CompleteBooleanAlgebra B]

structure Generic (M : Hull.{u}) (B : Type u) [CompleteBooleanAlgebra B] where
  holds : B → Prop
  top : holds ⊤
  bot : ¬holds ⊥
  mono : ∀ {a b}, a ≤ b → holds a → holds b
  meet : ∀ {a b}, holds a → holds b → holds (a ⊓ b)
  joins : ∀ s : Set B, Has M s → holds (sSup s) → ∃ b ∈ s, Has M b ∧ holds b

def Rich (M : Hull.{u}) (B : Type u) [CompleteBooleanAlgebra B] :=
  Has M (⊤ : B) ∧ Has M (∅ : Set B) ∧
    ∀ s : Set B, Has M s → ∀ p : B, Has M p → ⊥ < p →
      ∃ q : B, Has M q ∧ ⊥ < q ∧ q ≤ p ∧
        (q ≤ (sSup s)ᶜ ∨ ∃ b ∈ s, Has M b ∧ q ≤ b)

theorem rich : ∀ᶠ M in club, Rich M B := by
  apply (has (⊤ : B)).and
  apply (has (∅ : Set B)).and
  apply diagonalS
  intro s
  apply diagonalS
  intro p
  by_cases hp : ⊥ < p
  · by_cases hd : p ≤ (sSup s)ᶜ
    · exact (has p).mono fun _ h _ => ⟨p,h,hp,le_rfl,Or.inl hd⟩
    have hm : ∃ b ∈ s, ⊥ < p ⊓ b := by
      by_contra! hn
      apply hd
      apply le_compl_iff_disjoint_right.mpr
      rw [sSup_eq_iSup]
      exact disjoint_iSup_iff.mpr fun b => disjoint_iSup_iff.mpr fun hb =>
        disjoint_iff_inf_le.mpr (by by_contra h; exact hn b hb (lt_of_le_not_ge bot_le h))
    obtain ⟨b,hb,hpb⟩ := hm
    filter_upwards [has b, has (p ⊓ b)] with _ h h'
    exact fun _ => ⟨_,h',hpb,inf_le_left,Or.inr ⟨_,hb,h,inf_le_right⟩⟩
  · exact Eventually.of_forall fun _ h => (hp h).elim

theorem exist_through {M : Hull.{u}} (hc : M.Countable) (hr : Rich M B)
    {p : B} (hp : Has M p) (hpos : ⊥ < p) : ∃ G : Generic M B, G.holds p := by
  let S := {s : Set B | Has M s}
  have hs : S.Countable := hc.preimage small_inj
  obtain ⟨e,he⟩ := hs.exists_eq_range ⟨_,hr.2.1⟩
  have he' (n : ℕ) : Has M (e n) := by
    change e n ∈ S
    rw [he]
    exact ⟨n,rfl⟩
  let P := {b : B // Has M b ∧ ⊥ < b}
  have step (n : ℕ) (a : P) : ∃ b : P, b.val ≤ a.val ∧
      (b.val ≤ (sSup (e n))ᶜ ∨ ∃ z ∈ e n, Has M z ∧ b.val ≤ z) := by
    obtain ⟨b,hb,hb',h⟩ := hr.2.2 _ (he' n) a.val a.property.1 a.property.2
    exact ⟨⟨b,hb,hb'⟩,h⟩
  choose f hf using step
  let a : ℕ → P := Nat.rec ⟨p,hp,hpos⟩ f
  have ha : Antitone (fun n => (a n).val) := antitone_nat_of_succ_le fun n => (hf n (a n)).1
  let H (b : B) := ∃ n, (a n).val ≤ b
  have hmeet {x y} (hx : H x) (hy : H y) : H (x ⊓ y) := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    exact ⟨max i j,le_inf ((ha (le_max_left _ _)).trans hi) ((ha (le_max_right _ _)).trans hj)⟩
  have hb : ¬H ⊥ := fun ⟨n,hn⟩ => (a n).property.2.not_ge hn
  refine ⟨⟨H,⟨0,le_top⟩,hb,fun {_ _} h ⟨n,hn⟩ => ⟨n,hn.trans h⟩,@hmeet,?_⟩,⟨0,le_rfl⟩⟩
  intro s hsm h
  obtain ⟨n,rfl⟩ := (show s ∈ Set.range e from he ▸ (show s ∈ S from hsm))
  rcases (hf n (a n)).2 with hl | ⟨z,hz,hzm,hz'⟩
  · have hc' := hmeet h (show H (sSup (e n))ᶜ from ⟨n+1,hl⟩)
    rw [inf_compl_eq_bot] at hc'
    exact (hb hc').elim
  · exact ⟨_,hz,hzm,n+1,hz'⟩

theorem nonvacuous [Nontrivial B] {P : Hull.{u} → Prop} (h : ∀ᶠ M in club, P M)
    {s : Hull.{u}} (hs : s.Countable) :
    ∃ M : Hull, M.Countable ∧ s ⊆ M ∧ P M ∧ Nonempty (Generic M B) := by
  obtain ⟨M,hc,hsub,hM,hr⟩ := cofinal (h.and (rich (B := B))) hs
  obtain ⟨G,_⟩ := exist_through hc hr hr.1 bot_lt_top
  exact ⟨M,hc,hsub,hM,⟨G⟩⟩

end IU1794.Extension
end
