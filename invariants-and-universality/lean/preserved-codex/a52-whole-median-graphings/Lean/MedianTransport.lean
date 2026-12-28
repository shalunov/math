import MedianWalls

/-
The finite-label reduction, using only a path relation and right
Følner sets. An enumeration fixes the order for all observers.
-/
namespace MedianCore
noncomputable section
open Finset
open scoped Classical
variable {X H Γ : Type*} [PartialOrder H] [Group Γ]

/-- Left action convention: the last edge multiplies on the left.
The abstract relation is realized by finite labeled paths.
The endpoint condition only constrains paths of identity label. -/
structure PathLabels (X Γ : Type*) [Group Γ] where
  P : X → X → Γ → Prop
  enum : ℕ → Γ
  onto : Function.Surjective enum
  empty : ∀ x, P x x 1
  rev : ∀ {x y s}, P x y s → P y x s⁻¹
  join : ∀ {x y z s t}, P x y s → P y z t → P x z (t*s)
  identity : ∀ {x y}, P x y 1 → x = y

namespace PathLabels
variable (L : PathLabels X Γ)

lemma unique {x y z : X} {s : Γ} (hy : L.P x y s) (hz : L.P x z s) : y = z := by
  have h := L.join (L.rev hy) hz
  rw [mul_inv_cancel] at h
  exact L.identity h

lemma compose_iff {x y : X} {s : Γ} (hp : L.P x y s) (z : X) (g : Γ) :
    L.P y z g ↔ L.P x z (g*s) := by
  refine ⟨fun h => L.join hp h, ?_⟩
  intro h
  have hh := L.join (L.rev hp) h
  rw [mul_inv_cancel_right] at hh
  exact hh

lemma available (x : X) (g : Γ) : ∃ n, ∃ z, L.P x z (L.enum n * g) := by
  obtain ⟨n,hn⟩ := L.onto g⁻¹
  exact ⟨n,x,by rw [hn,inv_mul_cancel]; exact L.empty x⟩

def first (x : X) (g : Γ) : ℕ := Nat.find (L.available x g)

lemma chosen (x : X) (g : Γ) : ∃ z, L.P x z (L.enum (L.first x g) * g) :=
  Nat.find_spec (L.available x g)

def Q (x : X) (g : Γ) : X := (L.chosen x g).choose

lemma Q_spec (x : X) (g : Γ) : L.P x (L.Q x g) (L.enum (L.first x g) * g) :=
  (L.chosen x g).choose_spec

lemma same_index {x y : X} {s : Γ} (hp : L.P x y s) (g : Γ) :
    L.first y g = L.first x (g*s) := by
  apply le_antisymm
  · apply Nat.find_min' (L.available y g)
    refine ⟨L.Q x (g*s), (L.compose_iff hp _ _).mpr ?_⟩
    rw [mul_assoc]
    exact L.Q_spec x _
  · apply Nat.find_min' (L.available x (g*s))
    refine ⟨L.Q y g, ?_⟩
    rw [← mul_assoc]
    exact (L.compose_iff hp _ _).mp (L.Q_spec y g)

theorem transport {x y : X} {s : Γ} (hp : L.P x y s) (g : Γ) :
    L.Q y g = L.Q x (g*s) := by
  have h := (L.compose_iff hp _ _).mp (L.Q_spec y g)
  rw [mul_assoc, L.same_index hp] at h
  exact L.unique h (L.Q_spec x (g*s))

/-- A fixed finite product set for every component, defined solely
by the common list of labels and the requested graph radius. -/
def words (S : Finset Γ) : ℕ → Finset Γ
  | 0 => {1}
  | n+1 => words S n ∪ ((words S n) ×ˢ S).image (fun p => p.2 * p.1)

structure OnGraph (W : Walls X H) (S : Finset Γ) : Prop where
  zero : ∀ x y, W.S.d x y = 0 → x = y
  step : ∀ x y n, W.S.d x y ≤ n+1 → W.S.d x y ≤ n ∨
    ∃ z, W.S.d x z ≤ n ∧ W.S.d z y = 1
  label : ∀ x y, W.S.d x y = 1 → ∃ s ∈ S, L.P x y s

lemma word_bound {W : Walls X H} {S : Finset Γ} (hG : L.OnGraph W S)
    (n : ℕ) (x y : X) (hd : W.S.d x y ≤ n) : ∃ s ∈ words S n, L.P x y s := by
  induction n generalizing y with
  | zero =>
    have he := hG.zero x y (by omega)
    subst y
    exact ⟨1, by simp [words], L.empty x⟩
  | succ n ih =>
    rw [words]
    rcases hG.step _ _ _ hd with hh|⟨z,hz,hzy⟩
    · obtain ⟨s,hs,hp⟩ := ih y hh
      exact ⟨s,mem_union_left _ hs,hp⟩
    obtain ⟨s,hs,hp⟩ := ih z hz
    obtain ⟨t,ht,hq⟩ := hG.label z y hzy
    exact ⟨t*s,mem_union_right _ (mem_image.mpr
      ⟨(s,t),mem_product.mpr ⟨hs,ht⟩,rfl⟩), L.join hp hq⟩

def loss (F : Finset Γ) (s : Γ) : ℕ := (F.filter (fun g => g*s ∉ F)).card

def Good (F K : Finset Γ) (ε : ℝ) : Prop :=
  F.Nonempty ∧ ∀ s ∈ K, (loss F s : ℝ) ≤ ε * F.card

def RightFolner (Γ : Type*) [Group Γ] : Prop :=
  ∀ K : Finset Γ, ∀ ε : ℝ, 0 < ε → ∃ F, Good F K ε

def support (F : Finset Γ) (x : X) := F.image (L.Q x)

def wt (F : Finset Γ) (x z : X) : ℝ :=
  ((F.filter (fun g => L.Q x g = z)).card : ℝ) / F.card

def hits (F : Finset Γ) (x : X) (C : Set X) := F.filter (fun g => L.Q x g ∈ C)

lemma wt_sum (F : Finset Γ) (x : X) (U : Finset X) :
    ∑ z ∈ U, L.wt F x z = ((F.filter (fun g => L.Q x g ∈ U)).card : ℝ) / F.card := by
  unfold wt
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← Nat.cast_sum]
  exact congrArg (fun n : ℕ => (n:ℝ) * (F.card:ℝ)⁻¹)
    (sum_card_fiberwise_eq_card_filter F U (L.Q x))

lemma probability {F : Finset Γ} (hf : F.Nonempty) (x : X) :
    ∑ z ∈ L.support F x, L.wt F x z = 1 := by
  have he : F.filter (fun g => L.Q x g ∈ L.support F x) = F :=
    filter_true_of_mem (fun g hg => mem_image_of_mem _ hg)
  have hp : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hf
  rw [L.wt_sum, he, div_self hp.ne']


lemma side_mass (W : Walls X H) (F : Finset Γ) (x : X) (h : H) :
    W.cube.sideMass (L.support F x) (L.wt F x) h =
      ((L.hits F x (W.side h)).card : ℝ) / F.card := by
  let U := (L.support F x).filter (fun z => W.cube.inside z h)
  have he : F.filter (fun g => L.Q x g ∈ U) = L.hits F x (W.side h) := by
    ext g
    simp only [U, hits, mem_filter]
    exact ⟨fun hg => ⟨hg.1,hg.2.2⟩, fun hg => ⟨hg.1,mem_image_of_mem _ hg.1,hg.2⟩⟩
  rw [Cube.sideMass, ← sum_filter, L.wt_sum, he]

/-- A one-sided loss suffices. Reverse the ordered pair for the other bound. -/
lemma hits_le (F : Finset Γ) (C : Set X) {x y : X} {s : Γ} (hp : L.P x y s) :
    (L.hits F y C).card ≤ (L.hits F x C).card + loss F s := by
  let B := L.hits F y C
  have h1 : (B.filter (fun g => g*s ∈ F)).card ≤ (L.hits F x C).card := by
    apply card_le_card_of_injOn (fun g => g*s)
    · intro g hg
      obtain ⟨hb,hg'⟩ := mem_filter.mp hg
      have hmem := (mem_filter.mp hb).2
      rw [L.transport hp] at hmem
      exact mem_filter.mpr ⟨hg',hmem⟩
    · exact fun _ _ _ _ he => mul_right_cancel he
  have h2 : (B.filter (fun g => g*s ∉ F)).card ≤ loss F s := by
    apply card_le_card
    intro g hg
    obtain ⟨hb,hg'⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨(mem_filter.mp hb).1,hg'⟩
  exact (card_filter_add_card_filter_not (s := B) (fun g => g*s ∈ F)).symm.trans_le
    (Nat.add_le_add h1 h2)

lemma mass_le {W : Walls X H} {S F : Finset Γ} (hG : L.OnGraph W S)
    (hf : Good F (words S W.cube.R) W.cube.ε) (x y : X) (hd : W.S.d x y ≤ W.cube.R)
    (h : H) :
    W.cube.sideMass (L.support F y) (L.wt F y) h ≤
      W.cube.sideMass (L.support F x) (L.wt F x) h + W.cube.ε := by
  obtain ⟨s, hs, hp⟩ := L.word_bound hG _ x y hd
  have hc : ((L.hits F y (W.side h)).card:ℝ) ≤
      (L.hits F x (W.side h)).card + (loss F s : ℝ) := by
    exact_mod_cast L.hits_le F (W.side h) hp
  have hn : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hf.1
  rw [L.side_mass, L.side_mass, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  exact hc.trans (add_le_add le_rfl (hf.2 s hs))

def rows {W : Walls X H} {S F : Finset Γ} (hG : L.OnGraph W S)
    (hf : Good F (words S W.cube.R) W.cube.ε) : W.cube.Rows where
  support := L.support F
  wt := L.wt F
  nonneg := by intro x z _; unfold wt; positivity
  prob := L.probability hf.1
  near := by
    intro x y hxy h
    have hyx : W.S.d y x ≤ W.cube.R := (W.S.symm y x).trans_le hxy
    rw [abs_sub_le_iff]
    constructor
    · linarith [L.mass_le hG hf y x hyx h]
    · linarith [L.mass_le hG hf x y hxy h]

/-- This theorem can be applied to every component with one preselected
F, since Good refers only to S, R and ε. -/
theorem fixed_folner {W : Walls X H} {S F : Finset Γ} (hG : L.OnGraph W S)
    (hf : Good F (words S W.cube.R) W.cube.ε) :
    ∃ a : X → X, (L.rows hG hf).Anchors a ∧
      (∀ y z, a y = a z → W.S.d y z ≤ 2 * (W.D * W.cube.T + W.S.r)) ∧
      (∀ x, ((W.ball x W.S.r).image a).card ≤ Cube.Rows.multiplicity W.D) :=
  W.bounded_multiplicity (L.rows hG hf)

theorem labeled_components {W : Walls X H} {S : Finset Γ} (hG : L.OnGraph W S)
    (hg : RightFolner Γ) :
    ∃ F : Finset Γ, ∃ hf : Good F (words S W.cube.R) W.cube.ε,
      ∃ a : X → X, (L.rows hG hf).Anchors a ∧
        (∀ y z, a y = a z → W.S.d y z ≤ 2 * (W.D * W.cube.T + W.S.r)) ∧
        (∀ x, ((W.ball x W.S.r).image a).card ≤ Cube.Rows.multiplicity W.D) := by
  have he : 0 < W.cube.ε := by
    have := W.cube.Bpos'
    unfold Cube.ε
    positivity
  obtain ⟨F,hf⟩ := hg (words S W.cube.R) W.cube.ε he
  exact ⟨F,hf,L.fixed_folner hG hf⟩

end PathLabels
end
end MedianCore

