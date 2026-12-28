import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Card

/-
Finite Dilworth theorem and the counting coordinates for a family of walls.
Lean 4.35.0, mathlib v4.35.0. No Borel choice of chains is needed.
-/
noncomputable section

namespace MedianCore
namespace Chains
open Finset
open scoped Classical

variable {H : Type*} [PartialOrder H] {F A : Finset H} {n : ℕ}

def Anti (A : Finset H) : Prop := ∀ h ∈ A, ∀ k ∈ A, h < k → False

def Width (F : Finset H) (n : ℕ) : Prop :=
  ∀ A ⊆ F, Anti A → A.card ≤ n

def Color (F : Finset H) (n : ℕ) (f : H → ℕ) : Prop :=
  (∀ h ∈ F, f h < n) ∧ (∀ h ∈ F, ∀ k ∈ F, f h = f k → h ≤ k ∨ k ≤ h)

def below (F A : Finset H) := F.filter (fun h => ∃ a ∈ A, h ≤ a)
def above (F A : Finset H) := F.filter (fun h => ∃ a ∈ A, a ≤ h)

lemma Anti.le {a b : H} (hA : Anti A) (ha : a ∈ A) (hb : b ∈ A)
    (h : a ≤ b) : b ≤ a := by
  by_contra hba
  exact hA a ha b hb (lt_of_le_not_ge h hba)

lemma Width.mono {J : Finset H} (hw : Width F n) (hj : J ⊆ F) : Width J n :=
  fun T ht => hw T (ht.trans hj)

lemma in_below (hA : A ⊆ F) : A ⊆ below F A :=
  fun a ha => mem_filter.mpr ⟨hA ha, a, ha, le_rfl⟩

lemma in_above (hA : A ⊆ F) : A ⊆ above F A :=
  fun a ha => mem_filter.mpr ⟨hA ha, a, ha, le_rfl⟩

lemma covered (hw : Width F n) (hAF : A ⊆ F) (hA : Anti A) (hc : A.card = n)
    {x : H} (hx : x ∈ F) (hn : x ∉ below F A) : x ∈ above F A := by
  by_contra h
  have he : x ∉ A := fun ha => hn (in_below hAF ha)
  have hanti : Anti (insert x A) := by
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · exact hab.false
    · exact hn (mem_filter.mpr ⟨hx, b, hb', hab.le⟩)
    · exact h (mem_filter.mpr ⟨hx, a, ha', hab.le⟩)
    · exact hA a ha' b hb' hab
  have hcard := hw _ (insert_subset hx hAF) hanti
  rw [card_insert_of_notMem he, hc] at hcard
  omega

lemma Color.inj {f : H → ℕ} (hf : Color F n f) (hAF : A ⊆ F) (hA : Anti A) :
    Set.InjOn f A := by
  intro a ha b hb he
  rcases hf.2 a (hAF ha) b (hAF hb) he with hab|hba
  · exact le_antisymm hab (hA.le ha hb hab)
  · exact le_antisymm (hA.le hb ha hba) hba

/-- Every chain in a coloring with exactly as many colors as the
antichain meets that antichain. -/
lemma Color.matching {f : H → ℕ} (hf : Color F n f)
    (hAF : A ⊆ F) (hA : Anti A) (hc : A.card = n) :
    ∃ g : H → H, ∀ x ∈ F, g x ∈ A ∧ f (g x) = f x := by
  have image_eq : A.image f = range n := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun a ha => mem_range.mpr (hf.1 a (hAF ha)))
    · rw [card_image_of_injOn (hf.inj hAF hA), card_range, hc]
  have hex (x : H) (hx : x ∈ F) : ∃ a ∈ A, f a = f x := by
    apply mem_image.mp
    rw [image_eq]
    exact mem_range.mpr (hf.1 x hx)
  refine ⟨fun x => if hx : x ∈ F then (hex x hx).choose else x, ?_⟩
  intro x hx
  simp only [dite_eq_left hx]
  exact (hex x hx).choose_spec


lemma join_colors (hw : Width F n) (hAF : A ⊆ F) (hA : Anti A)
    (hc : A.card = n) {f g : H → ℕ} (hf : Color (below F A) n f)
    (hg : Color (above F A) n g) : ∃ w, Color F n w := by
  obtain ⟨p, hp⟩ := hg.matching (in_above hAF) hA hc
  have link (x : H) (hx : x ∈ below F A) (y : H) (hy : y ∈ above F A)
      (he : f x = f (p y)) : x ≤ y := by
    have hpa := (hp y hy).1
    have h1 : x ≤ p y := by
      rcases hf.2 x hx _ (in_below hAF hpa) he with h|h
      · exact h
      obtain ⟨a, ha, hxa⟩ := (mem_filter.mp hx).2
      exact hxa.trans (hA.le hpa ha (h.trans hxa))
    have h2 : p y ≤ y := by
      rcases hg.2 _ (in_above hAF hpa) y hy (hp y hy).2 with h|h
      · exact h
      obtain ⟨a, ha, hay⟩ := (mem_filter.mp hy).2
      exact (hA.le ha hpa (hay.trans h)).trans hay
    exact h1.trans h2
  refine ⟨fun x => if x ∈ below F A then f x else f (p x), ?_, ?_⟩
  · intro x hx
    by_cases hl : x ∈ below F A
    · simpa [hl] using hf.1 _ hl
    · have hup := covered hw hAF hA hc hx hl
      simpa [hl] using hf.1 _ (in_below hAF (hp x hup).1)
  · intro x hx y hy he
    by_cases hlx : x ∈ below F A
    · by_cases hly : y ∈ below F A
      · exact hf.2 _ hlx _ hly (by simpa [hlx,hly] using he)
      · exact Or.inl (link _ hlx _ (covered hw hAF hA hc hy hly) (by simpa [hlx,hly] using he))
    · have hux := covered hw hAF hA hc hx hlx
      by_cases hly : y ∈ below F A
      · exact Or.inr (link _ hly _ hux (by simpa [hlx,hly] using he.symm))
      · have huy := covered hw hAF hA hc hy hly
        have he' : p x = p y := hf.inj (in_below hAF) hA (hp x hux).1 (hp y huy).1
          (by simpa [hlx,hly] using he)
        exact hg.2 _ hux _ huy (by rw [← (hp x hux).2, he', (hp y huy).2])


/-- Finite Dilworth theorem. If a full antichain splits the poset, glue
chain covers above and below it. Otherwise removing comparable minimal
and maximal elements decreases the width. -/
theorem dilworth (hw : Width F n) : ∃ f, Color F n f := by
  induction F using Finset.strongInductionOn generalizing n with
  | _ F ih =>
    by_cases he : F = ∅
    · exact ⟨fun _ => 0, by simp [Color,he]⟩
    obtain ⟨a, ha, hmin⟩ := F.exists_minimal (Finset.nonempty_iff_ne_empty.mpr he)
    obtain ⟨b, hab, hb, hmax⟩ := F.exists_le_maximal ha
    cases n with
    | zero =>
      have h1 := hw {a} (singleton_subset_iff.mpr ha) (by simp [Anti])
      simp at h1
    | succ n =>
      by_cases split : ∃ A ⊆ F, Anti A ∧ A.card = n+1 ∧ below F A ⊂ F ∧ above F A ⊂ F
      · obtain ⟨A, hAF, hA, hc, hl, hu⟩ := split
        obtain ⟨f, hf⟩ := ih _ hl (hw.mono hl.1)
        obtain ⟨g, hg⟩ := ih _ hu (hw.mono hu.1)
        exact join_colors hw hAF hA hc hf hg
      let J := F.filter (fun h => h ≠ a ∧ h ≠ b)
      have hj : J ⊂ F := (ssubset_iff_of_subset (filter_subset _ _)).mpr
        ⟨a, ha, by simp⟩
      have hwj : Width J n := by
        intro A hAJ hA
        have hAF := hAJ.trans hj.1
        have hh := hw _ hAF hA
        by_contra! hbad
        apply split
        refine ⟨A, hAF, hA, by omega, ?_, ?_⟩
        · refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨b, hb, ?_⟩
          intro h
          obtain ⟨k, hk, hbk⟩ := (mem_filter.mp h).2
          exact (mem_filter.mp (hAJ hk)).2.2 (le_antisymm (hmax (hAF hk) hbk) hbk)
        · refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨a, ha, ?_⟩
          intro h
          obtain ⟨k, hk, hka⟩ := (mem_filter.mp h).2
          exact (mem_filter.mp (hAJ hk)).2.1 (le_antisymm hka (hmin (hAF hk) hka))
      obtain ⟨f, hf⟩ := ih _ hj hwj
      refine ⟨fun x => if x ∈ J then f x else n, ?_, ?_⟩
      · intro x _
        by_cases hx : x ∈ J
        · simpa [hx] using Nat.lt_succ_of_lt (hf.1 x hx)
        · simp [hx]
      · intro x hx y hy hxy
        have alt (t : H) (ht : t ∈ F) (htj : t ∉ J) : t = a ∨ t = b := by
          by_cases hta : t = a
          · exact Or.inl hta
          exact Or.inr (by
            by_contra htb
            exact htj (mem_filter.mpr ⟨ht, hta, htb⟩))
        by_cases hxj : x ∈ J <;> by_cases hyj : y ∈ J
        · exact hf.2 _ hxj _ hyj (by simpa [hxj,hyj] using hxy)
        · exact False.elim ((hf.1 x hxj).ne (by simpa [hxj,hyj] using hxy))
        · exact False.elim ((hf.1 y hyj).ne (by simpa [hxj,hyj] using hxy.symm))
        · rcases alt x hx hxj with rfl|rfl <;> rcases alt y hy hyj with rfl|rfl
          · exact Or.inl le_rfl
          · exact Or.inl hab
          · exact Or.inr hab
          · exact Or.inl le_rfl


variable {X : Type*}

/-- Count exactly one wall when the two vertices choose different sides. -/
def cuts (F : Finset H) (P Q : H → Prop) := F.filter (fun h => ¬(P h ↔ Q h))

omit [PartialOrder H] in
lemma nested_count {P Q : H → Prop} (h : ∀ t ∈ F, P t → Q t) :
    (cuts F P Q).card = Nat.dist (F.filter P).card (F.filter Q).card := by
  have sub : F.filter P ⊆ F.filter Q := by
    intro t ht
    obtain ⟨htF, hpt⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨htF, h t htF hpt⟩
  have hd : cuts F P Q = F.filter Q \ F.filter P := by
    ext t
    simp only [cuts, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨ht, hn⟩
      have hp : ¬ P t := fun hp => hn ⟨h t ht, fun _ => hp⟩
      have hq : Q t := by
        by_contra hq
        exact hn ⟨h t ht, fun hq' => False.elim (hq hq')⟩
      exact ⟨⟨ht,hq⟩, fun h' => hp h'.2⟩
    · rintro ⟨⟨ht,hq⟩,hn⟩
      exact ⟨ht, fun he => hn ⟨ht, he.mpr hq⟩⟩
  rw [hd, card_sdiff_of_subset sub, Nat.dist_eq_sub_of_le (card_le_card sub)]

lemma chain_count (hchain : ∀ h ∈ F, ∀ k ∈ F, h ≤ k ∨ k ≤ h)
    {P Q : H → Prop} (upP : ∀ {h k}, P h → h ≤ k → P k)
    (upQ : ∀ {h k}, Q h → h ≤ k → Q k) :
    (cuts F P Q).card = Nat.dist (F.filter P).card (F.filter Q).card := by
  by_cases sub : ∀ h ∈ F, P h → Q h
  · exact nested_count sub
  push Not at sub
  obtain ⟨h, hh, hp, hq⟩ := sub
  have sub' : ∀ k ∈ F, Q k → P k := by
    intro k hk hqk
    rcases hchain _ hh _ hk with hle|hle
    · exact upP hp hle
    · exact False.elim (hq (upQ hqk hle))
  have hs : cuts F P Q = cuts F Q P := by
    ext t
    simp only [cuts, mem_filter]
    rw [show (P t ↔ Q t) ↔ (Q t ↔ P t) from iff_comm]
  rw [hs, Nat.dist_comm, nested_count sub']

/-- Bounded width gives simultaneous isometric coordinates for all
membership patterns from upper sets. -/
theorem coordinates (hw : Width F n) (hn : 0 < n)
    (inside : X → H → Prop)
    (up : ∀ {x h k}, inside x h → h ≤ k → inside x k) :
    ∃ c : X → Fin n → ℕ, ∀ x y,
      (cuts F (inside x) (inside y)).card = ∑ i, Nat.dist (c x i) (c y i) := by
  obtain ⟨f, hf⟩ := dilworth hw
  let g (h : H) : Fin n := ⟨f h % n, Nat.mod_lt _ hn⟩
  have g_eq (h : H) (hh : h ∈ F) : (g h).val = f h := Nat.mod_eq_of_lt (hf.1 _ hh)
  let J (i : Fin n) := F.filter (fun h => g h = i)
  have chain (i : Fin n) : ∀ h ∈ J i, ∀ k ∈ J i, h ≤ k ∨ k ≤ h := by
    intro h hh k hk
    obtain ⟨ha, hi⟩ := mem_filter.mp hh
    obtain ⟨ka, ki⟩ := mem_filter.mp hk
    exact hf.2 _ ha _ ka (by rw [← g_eq h ha, ← g_eq k ka, hi, ki])
  refine ⟨fun x i => ((J i).filter (inside x)).card, ?_⟩
  intro x y
  have hmap : Set.MapsTo g (cuts F (inside x) (inside y)) (univ : Finset (Fin n)) :=
    fun h _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro i _
  have he : (cuts F (inside x) (inside y)).filter (fun h => g h = i) =
      cuts (J i) (inside x) (inside y) := by
    ext h
    simp only [cuts, J, mem_filter, and_right_comm]
  rw [he]
  exact chain_count (chain i) up up

end Chains
end MedianCore
end

