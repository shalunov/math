import CutNames1796

/-! Countable applications of the donor truth lemmas. A ground open
rectangle test computes the image cuts of a continuous operation. -/
noncomputable section
namespace IU1796
open Filter Topology IU1794.Extension
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

theorem someCount {A : Type} [Countable A] {f : A → B} {R : A → Predicate B}
    (h : ∀ i, Truth (f i) (R i)) :
    Truth (⨆ i, f i) (fun M G => ∃ i, R i M G) := by
  have t := Truth.someS fun i : ULift.{u} A => h i.down
  rw [show (⨆ i : ULift.{u} A, f i.down) = ⨆ i, f i from
    le_antisymm (iSup_le fun i => le_iSup f i.down)
      (iSup_le fun i => le_iSup_of_le (ULift.up i) le_rfl)] at t
  unfold Truth at *
  filter_upwards [t,countably (fun i : A => has (ULift.up.{u} i))] with M he ha G
  exact (he G).trans ⟨fun ⟨i,_,e⟩ => ⟨i.down,e⟩,fun ⟨i,e⟩ => ⟨_,ha i,e⟩⟩

theorem allCount {A : Type} [Countable A] {f : A → B} {R : A → Predicate B}
    (h : ∀ i, Truth (f i) (R i)) :
    Truth (⨅ i, f i) (fun M G => ∀ i, R i M G) := by
  have t := (someCount fun i => (h i).neg).neg
  rw [← compl_iInf,compl_compl] at t
  unfold Truth at *
  filter_upwards [t] with M e G
  simp only [e G,not_exists,not_not]

def Ground (P : Prop) (B : Type u) [CompleteBooleanAlgebra B] : B := by
  classical
  exact if P then ⊤ else ⊥

theorem truth_ground (P : Prop) : Truth (Ground P B) (fun _ _ => P) := by
  refine Eventually.of_forall fun _ G => ?_
  by_cases p : P
  · exact ⟨fun _ => p,fun _ => by simpa only [Ground,ite_eq_left p] using G.top⟩
  · exact ⟨fun h => (G.bot (by simpa only [Ground,ite_eq_right p] using h)).elim,fun h => (p h).elim⟩

abbrev Box := ℚ × ℚ × ℚ × ℚ
def inside (v : Box) (z : ℝ × ℝ) : Prop :=
  ((v.1 : ℝ) < z.1 ∧ z.1 ≤ (v.2.1 : ℝ)) ∧
  ((v.2.2.1 : ℝ) < z.2 ∧ z.2 ≤ (v.2.2.2 : ℝ))

def good (f : ℝ × ℝ → ℝ) (q : ℚ) (v : Box) : Prop :=
  ∀ z, inside v z → (q : ℝ) < f z

lemma in_interval (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℚ, ((a : ℝ) < x ∧ x ≤ (b : ℝ)) ∧
      ∀ y : ℝ, ((a : ℝ) < y ∧ y ≤ (b : ℝ)) → dist y x < δ := by
  obtain ⟨a,h1,h2⟩ := exists_rat_btwn (sub_lt_self x hδ)
  obtain ⟨b,h3,h4⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
  refine ⟨a,b,⟨h2,h3.le⟩,fun y hy => ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hy.1,hy.2]

lemma box_iff {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : ContinuousAt f z) (q : ℚ) :
    (∃ v, good f q v ∧ inside v z) ↔ (q : ℝ) < f z := by
  refine ⟨fun ⟨_,e,k⟩ => e _ k,fun hq => ?_⟩
  obtain ⟨δ,hd,e⟩ := Metric.eventually_nhds_iff.mp
    (h.eventually (lt_mem_nhds hq))
  obtain ⟨a,b,hab,k⟩ := in_interval z.1 hd
  obtain ⟨c,d,hcd,l⟩ := in_interval z.2 hd
  refine ⟨(a,b,c,d),fun t ht => e ?_,hab,hcd⟩
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨k _ ht.1,l _ ht.2⟩

def imageTable (f : ℝ × ℝ → ℝ) (a b : Table B) : Table B :=
  fun n q => ⨆ v : Box, Ground (good f q v) B ⊓
    ((a n v.1 ⊓ (a n v.2.1)ᶜ) ⊓ (b n v.2.2.1 ⊓ (b n v.2.2.2)ᶜ))

theorem eval_calc (f : ℝ × ℝ → ℝ) (a b : Table B) :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ x y : ℕ → ℝ, Reads G a x → Reads G b y →
      (∀ n, ContinuousAt f (x n,y n)) → Reads G (imageTable f a b) (fun n => f (x n,y n)) := by
  have t (n : ℕ) (q : ℚ) := someCount fun v : Box =>
    (truth_ground (B := B) (good f q v)).and
      (((Truth.atom (a n v.1)).and (Truth.atom (a n v.2.1)).neg).and
        ((Truth.atom (b n v.2.2.1)).and (Truth.atom (b n v.2.2.2)).neg))
  unfold Truth at t
  filter_upwards [countably (fun n => countably (t n))] with M hm G x y hx hy hc n q
  apply (hm n q G).trans
  unfold Reads at hx hy
  simp only [hx,hy,not_lt]
  exact box_iff (hc n) q

def ClosedAt {M : Hull.{u}} (G : Generic M B) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y, Coded G x → Coded G y → (∀ n, ContinuousAt f (x n,y n)) →
    Coded G (fun n => f (x n,y n))

theorem closedAt (f : ℝ × ℝ → ℝ) :
    ∀ᶠ M in club, ∀ G : Generic M B, ClosedAt G f := by
  have t (a b : Table B) := (has (imageTable f a b)).and (eval_calc f a b)
  filter_upwards [diagonalS fun a => diagonalS (t a)] with M hm G x y hx hy hc
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,hk⟩ := hy
  exact ⟨_,(hm a ha b hb).1,(hm a ha b hb).2 G x y he hk hc⟩

end IU1796
