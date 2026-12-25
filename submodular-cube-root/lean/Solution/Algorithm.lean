import Solution.Parameters

/-! # From a finite submodular sample to a coverage fit and a PMAC predictor -/

/-! ## Fit -/
section
/-! Positive sample rows, including repeats. The original n is retained.
All coefficients in the fitting LP are determined by input data and q. -/
noncomputable section
open Finset
namespace Cube.Fit
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

def dot (x y : I → ℝ) := ∑ j, x j * y j
def score (A : I → Finset V) (p q : I → ℝ) (E : Finset V) :=
  (∑ j, p j * hit E (A j)) - ∑ j, q j * hit E (A j)
def tests (A : I → Finset V) (p q : I → ℝ) (u : V → ℝ) :=
  (∑ j, p j * (1 - ∏ i ∈ A j, (1-u i))) - ∑ j, q j * (1 - ∏ i ∈ A j, (1-u i))
structure Scales (v t : I → ℝ) : Prop where
  pos : ∀ j, 0 < t j
  low : ∀ j, 2*t j ≤ v j
  high : ∀ j, v j < 4*t j
  sep : ∀ i j, t i < t j → 2*t i ≤ t j
def levels (t : I → ℝ) := univ.image t

structure LP (A : I → Finset V) (v t q : I → ℝ)
    (δ : ℝ → V → ℝ) (y : I → V → ℝ) (d : ℝ → I → I → ℝ) : Prop where
  delta : ∀ s ∈ levels t, ∀ i, 0 ≤ δ s i
  pos : ∀ j i, 0 ≤ y j i
  support : ∀ j i, i ∉ A j → y j i = 0
  bound : ∀ j i, y j i ≤ δ (t j) i
  low : ∀ j, v j / 8 ≤ ∑ i, y j i
  high : ∀ j, ∑ i, y j i ≤ t j
  rows : ∀ j b, ∑ i ∈ A b, y j i ≤ v b
  dpos : ∀ s ∈ levels t, ∀ b c, 0 ≤ d s b c
  pair : ∀ s ∈ levels t, ∀ b c, ∀ i ∈ A b ∩ A c, δ s i ≤ d s b c
  budget : ∑ s ∈ levels t, s * (∑ b, q b * ∑ c, q c * d s b c) ≤ 2

def Good (A : I → Finset V) (v : I → ℝ) : Prop :=
  ∃ f : Finset V → ℝ, Target f ∧ ∀ j, 99/100 * v j ≤ f (A j) ∧ f (A j) ≤ v j

def Traces (A : I → Finset V) (v : I → ℝ) (K : ℝ) (S : Finset (Finset V)) :=
  ∃ w : Finset V → ℝ, (∀ E, 0 ≤ w E) ∧ (∀ E, E ∉ S → w E = 0) ∧
    ∀ i, v i ≤ coverage w (A i) ∧ coverage w (A i) ≤ K * v i
end Cube.Fit
end
end

/-! ## Feasible -/
section
/-! ## Feasibility, including the rounded labels of Section 8

For each scale s, take a state minimizing the drift subject to f(T) ≤ s.
The integral of this lower envelope on the disjoint intervals [s/2,s] costs
at most one by the finite maximum principle. Only the existence proof uses
these states or values of f off the sample.
-/

noncomputable section
open Finset
namespace Cube.Fit
namespace Feas
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
  {A : I → Finset V} {v t q : I → ℝ} {f Q : Finset V → ℝ}

def push (A : I → Finset V) (q : I → ℝ) (B : Finset V) :=
  ∑ j, if A j = B then q j else 0

lemma cost_push (A : I → Finset V) (q : I → ℝ) (u : Finset V → ℝ) :
    cost (push A q) u = ∑ j, q j * u (A j) := by
  simp only [cost, push, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma drift_push (A : I → Finset V) (q : I → ℝ) (f : Finset V → ℝ) (T : Finset V) :
    drift f (push A q) T =
      ∑ b, q b * ∑ c, q c * (gain f T (A b) - gain f (T ∪ A c) (A b)) := by
  rw [drift,cost_push]
  simp only [phi, ← cost_sub]
  simp only [cost_push, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

def rem (s a : ℝ) := max (s-a) 0 - max (s/2-a) 0
def W (S : Finset ℝ) (D : ℝ → ℝ) (a : ℝ) := ∑ s ∈ S, rem s a * D s

lemma rem_diff {a b : ℝ} (h : a < b) (s : ℝ) :
    rem s a - rem s b ≤ b-a := by
  have hu : max (s/2-b) 0 ≤ max (s/2-a) 0 := max_le_max (by linarith) le_rfl
  have hl : max (s-a) 0 ≤ b-a + max (s-b) 0 :=
    max_le (by linarith [le_max_left (s-b) (0:ℝ)]) (by linarith [le_max_right (s-b) (0:ℝ)])
  unfold rem
  linarith only [hu,hl]

lemma envelope (sc : Scales v t) (D : ℝ → ℝ) (hd : ∀ s, 0 ≤ D s)
    {x R : ℝ} (hR : 0 ≤ R) (bound : ∀ s ∈ levels t, x ≤ s → D s ≤ R)
    (y : ℝ) (xy : x < y) :
    W (levels t) D x - W (levels t) D y ≤ (y-x)*R := by
  refine subdivide (levels t)
    (fun a b => x ≤ a → W (levels t) D a - W (levels t) D b ≤ (b-a)*R) ?_ ?_ x y xy le_rfl
  · intro a b c hab _ h₁ h₂ hx
    linarith only [h₁ hx,h₂ (hx.trans hab.le)]
  intro a b ab hs hx
  have sep : ∀ s ∈ levels t, ∀ u ∈ levels t, s < u → 2*s ≤ u := by
    intro s hs' u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact sc.sep i j
  have zero (s) (ht : s ∈ levels t) (e : ¬(b ≤ s ∧ s < 2*b)) :
      rem s a * D s - rem s b * D s = 0 := by
    rcases hs s ht with h|h
    · have f : rem s a = 0 := by
        obtain ⟨i,_,rfl⟩ := mem_image.mp ht
        rw [rem, max_eq_right (by linarith), max_eq_right (by linarith [sc.pos i]), sub_self]
      have g : rem s b = 0 := by
        obtain ⟨i,_,rfl⟩ := mem_image.mp ht
        rw [rem, max_eq_right (by linarith), max_eq_right (by linarith [sc.pos i]), sub_self]
      rw [f,g,sub_self]
    · have ha := le_of_not_gt (fun k => e ⟨h,k⟩)
      rw [rem,rem,max_eq_left (by linarith),max_eq_left (by linarith),
        max_eq_left (by linarith),max_eq_left (by linarith)]
      ring
  unfold W
  rw [← sum_sub_distrib]
  by_cases hz : ∃ s ∈ levels t, b ≤ s ∧ s < 2*b
  · obtain ⟨s,hs',hbs,hsb⟩ := hz
    rw [sum_eq_single_of_mem s hs', ← sub_mul]
    · exact (mul_le_mul_of_nonneg_right (rem_diff ab s) (hd s)).trans
        (mul_le_mul_of_nonneg_left (bound _ hs' ((hx.trans ab.le).trans hbs)) (sub_nonneg.mpr ab.le))
    intro u hu ne
    apply zero u hu
    rintro ⟨hbu,hub⟩
    rcases ne.lt_or_gt with h|h
    · linarith [sep u hu s hs' h]
    · linarith [sep s hs' u hu h]
  · rw [sum_eq_zero (fun s hs' => zero s hs' (fun k => hz ⟨s,hs',k⟩))]
    exact mul_nonneg (sub_nonneg.mpr ab.le) hR

/-- The potential of the selected states at 0 cannot exceed one. -/
lemma pick_states (hf : Target f) (sc : Scales v t) (hQ : ∀ B, 0 ≤ Q B)
    (cq : cost Q f ≤ 1) (last : ∀ s ∈ levels t, s ≤ f univ) :
    ∃ T : ℝ → Finset V, (∀ s ∈ levels t, f (T s) ≤ s) ∧
      ∑ s ∈ levels t, s * drift f Q (T s) ≤ 2 := by
  have pos (s) (hs : s ∈ levels t) : 0 < s := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact sc.pos i
  have ex (s : ℝ) : ∃ T, s ∈ levels t →
        f T ≤ s ∧ ∀ U, f U ≤ s → drift f Q T ≤ drift f Q U := by
    by_cases h : s ∈ levels t
    · let C := univ.filter fun T => f T ≤ s
      have h0 : ∅ ∈ C := mem_filter.mpr ⟨mem_univ _,hf.empty.trans_le (pos _ h).le⟩
      obtain ⟨U,hU,minU⟩ := C.exists_min_image (drift f Q) ⟨∅,h0⟩
      exact ⟨U,fun _ => ⟨(mem_filter.mp hU).2,fun Y hY =>
        minU Y (mem_filter.mpr ⟨mem_univ _,hY⟩)⟩⟩
    · exact ⟨∅,fun hs => (h hs).elim⟩
  choose T ht using ex
  refine ⟨T,fun s hs => (ht _ hs).1,?_⟩
  let D := fun s => drift f Q (T s)
  let G := W (levels t) D
  have hd (U) : 0 ≤ drift f Q U := cost_nn hQ (hf.phi_drop hQ _)
  have e : G (f univ) ≤ 0 := by
    apply le_of_eq
    apply sum_eq_zero
    intro s hs
    have h := last _ hs
    rw [rem,max_eq_right (by linarith),max_eq_right (by linarith [pos s hs])]
    simp
  have w : G 0 ≤ 1 := by
    by_contra! bad
    let H := (1 + G 0) / 2
    have hh : cost Q f < H := by unfold H; linarith
    have h := maximum_principle hf hQ hh zero_lt_one G e (by
      intro U b hb
      rw [one_mul]
      exact envelope sc D (fun s => hd (T s)) (hd U)
        (fun _ hs => (ht _ hs).2 U) _ hb)
    have hp : 0 < H := by unfold H;linarith
    have hx := mul_le_mul_of_nonneg_left cq hp.le
    rw [one_mul] at h
    rw [mul_one] at hx
    unfold H at h hx
    linarith only [h,hx,bad]
  have eq : (∑ s ∈ levels t, s * drift f Q (T s)) = 2*G 0 := by
    unfold G W
    rw [mul_sum]
    apply sum_congr rfl
    intro s hs
    have h := pos s hs
    unfold D rem
    rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  rw [eq]
  linarith only [w]

omit [Fintype I] in
/-- Scaling a supported greedy base at a selected state. -/
lemma scaled_base (hf : Target f) (sc : Scales v t)
    (ok : ∀ j, 99/100 * v j ≤ f (A j) ∧ f (A j) ≤ v j)
    (j : I) (T : Finset V) (hT : f T ≤ t j) :
    ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, i ∉ A j → y i = 0) ∧
      (∀ i, y i ≤ delta f T i / 2) ∧ v j/6 ≤ ∑ i, y i ∧ (∑ i, y i) ≤ t j ∧
      (∀ b, ∑ i ∈ A b, y i ≤ v b / 2) := by
  obtain ⟨x,hx,hs,hb,ha⟩ := hf.greedy T (A j)
  have pt := sc.pos j
  have lo := sc.low j
  have hi := sc.high j
  have pv : 0 < v j := by linarith
  have np : 0 ≤ t j / v j := by positivity
  have le : t j / v j ≤ 1/2 := by rw [div_le_iff₀ pv];linarith
  let y := fun i => (t j/v j) * x i
  have sub (B) : ∑ i ∈ B, y i ≤ gain f T B / 2 := by
    unfold y
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_right le (sum_nonneg fun i _ => hx i)).trans (by linarith [hb B])
  have eq : ∑ i, y i = t j / v j * gain f T (A j) := by
    have eu : ∑ i, x i = gain f T (A j) := by
      rw [← ha]
      exact (sum_subset (subset_univ (A j)) (fun i _ he => hs i he)).symm
    unfold y
    rw [← mul_sum,eu]
  refine ⟨y,fun i => mul_nonneg np (hx i),fun i he => by simp [y,hs i he],
    fun i => by simpa [delta] using sub {i},?_,?_,
    fun b => (sub (A b)).trans (by linarith [hf.gain_le T (A b),(ok b).2])⟩
  · rw [eq,div_mul_eq_mul_div,le_div_iff₀ pv]
    have lb : 99/100 * v j - t j ≤ gain f T (A j) := by
      unfold gain
      linarith [hf.mono (show A j ⊆ T ∪ A j from subset_union_right),(ok j).1]
    linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi.le),
      mul_le_mul_of_nonneg_left lb pt.le,mul_pos pt pv,
      mul_le_mul_of_nonneg_right hi.le pv.le]
  · rw [eq,div_mul_eq_mul_div,div_le_iff₀ pv]
    exact mul_le_mul_of_nonneg_left ((hf.gain_le T _).trans (ok j).2) pt.le
end Feas

open Feas
/-- The scale LP of Section 5 has a real feasible point for every normalized
    nonnegative q, including for the Section 8 rounded labels and repeated sets. -/
theorem feasible_margin {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {A : I → Finset V} {v t q : I → ℝ} (g : Good A v) (s : Scales v t)
    (hq : ∀ j, 0 ≤ q j) (cq : dot q v ≤ 1) :
    ∃ δ y d, LP A v t q δ y d ∧ (∀ j, v j/6 ≤ ∑ i, y j i) ∧
      (∀ j b, ∑ i ∈ A b, y j i ≤ v b/2) ∧
      (∑ u ∈ levels t, u * (∑ b, q b * ∑ c, q c * d u b c)) ≤ 1 := by
  obtain ⟨f,hf,ok⟩ := g
  have hQ (B) : 0 ≤ push A q B := sum_nonneg fun i _ => by split;exact hq i;exact le_rfl
  have hC : cost (push A q) f ≤ 1 := by
    rw [cost_push]
    exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ok i).2 (hq i)) cq
  have last (u) (hu : u ∈ levels t) : u ≤ f univ := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    linarith [s.pos j,s.low j,(ok j).1,hf.mono (subset_univ (A j))]
  obtain ⟨T,hT,hD⟩ := pick_states hf s hQ hC last
  have state (j) : f (T (t j)) ≤ t j := hT _ (mem_image_of_mem t (mem_univ _))
  choose y hy using fun j => scaled_base hf s ok j (T (t j)) (state j)
  let d := fun u b c => (gain f (T u) (A b) - gain f (T u ∪ A c) (A b)) / 2
  have cap : (∑ u ∈ levels t, u * (∑ b, q b * ∑ c, q c * d u b c)) ≤ 1 := by
    have e : (∑ u ∈ levels t, u * (∑ b, q b * ∑ c, q c * d u b c)) =
        (∑ u ∈ levels t, u * drift f (push A q) (T u))/2 := by
      simp only [d,drift_push,← mul_div_assoc,← Cube.sum_div]
    rw [e]
    linarith only [hD]
  refine ⟨fun u i => delta f (T u) i / 2,y,d,?_,fun j => (hy j).2.2.2.1,
    fun j => (hy j).2.2.2.2.2,cap⟩
  refine ⟨fun u _ i => div_nonneg (hf.gain_nn (T u) {i}) (by norm_num),fun j => (hy j).1,
    fun j => (hy j).2.1,fun j => (hy j).2.2.1,?_,fun j => (hy j).2.2.2.2.1,
    ?_,fun _ _ _ _ => div_nonneg (hf.drop_nn _ _ _) (by norm_num),?_,by linarith only [cap]⟩
  · intro j
    linarith only [(hy j).2.2.2.1,s.low j,s.pos j]
  · intro j b
    linarith only [(hy j).2.2.2.2.2 b,s.low b,s.pos b]
  · intro u _ b c i hi
    exact div_le_div_of_nonneg_right
      ((hf.gain_mono (T u) (singleton_subset_iff.mpr hi)).trans (hf.drop _ _ _)) (by norm_num)

theorem feasible_sixth {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {A : I → Finset V} {v t q : I → ℝ} (g : Good A v) (s : Scales v t)
    (hq : ∀ j, 0 ≤ q j) (cq : dot q v ≤ 1) :
    ∃ δ y d, LP A v t q δ y d ∧ (∀ j, v j/6 ≤ ∑ i, y j i) := by
  obtain ⟨δ,y,d,h,u,_⟩ := feasible_margin g s hq cq
  exact ⟨δ,y,d,h,u⟩

theorem feasible_seventh {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {A : I → Finset V} {v t q : I → ℝ} (g : Good A v) (s : Scales v t)
    (hq : ∀ j, 0 ≤ q j) (cq : dot q v ≤ 1) :
    ∃ δ y d, LP A v t q δ y d ∧ (∀ j, v j/7 ≤ ∑ i, y j i) := by
  obtain ⟨δ,y,d,h,u⟩ := feasible_sixth g s hq cq
  exact ⟨δ,y,d,h,fun j => by linarith only [u j,s.pos j,s.low j]⟩

theorem feasible {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {A : I → Finset V} {v t q : I → ℝ} (g : Good A v) (s : Scales v t)
    (hq : ∀ j, 0 ≤ q j) (cq : dot q v ≤ 1) :
    ∃ δ y d, LP A v t q δ y d := by
  obtain ⟨δ,y,d,h,_⟩ := feasible_sixth g s hq cq
  exact ⟨δ,y,d,h⟩

end Cube.Fit
end
end

/-! ## Prices -/
section
/-! ## Finite threshold tests in Section 6 -/
noncomputable section
open Finset
namespace Cube.Fit
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
  {A : I → Finset V} {v t p q : I → ℝ} {k s : ℝ}
  {δ : ℝ → V → ℝ} {y : I → V → ℝ} {d : ℝ → I → I → ℝ}

omit [Fintype I] in
lemma Scales.vpos (h : Scales v t) (j) : 0 < v j :=
  lt_of_lt_of_le (mul_pos (by norm_num) (h.pos j)) (h.low j)
lemma Scales.spos (h : Scales v t) (hs : s ∈ levels t) : 0 < s := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  exact h.pos i
lemma Scales.space (h : Scales v t) {a b : ℝ} (ha : a ∈ levels t)
    (hb : b ∈ levels t) (hab : a < b) : 2*a ≤ b := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  exact h.sep i j hab

def left (p t : I → ℝ) (s : ℝ) (j : I) := if t j = s then p j else 0
def flow (p t : I → ℝ) (y : I → V → ℝ) (s : ℝ) (i : V) :=
  ∑ j, left p t s j * y j i
def price (A : I → Finset V) (q v : I → ℝ) (i : V) :=
  ∑ j, if i ∈ A j then q j / v j else 0
def small (A : I → Finset V) (q v : I → ℝ) (k s : ℝ) (i : V) :=
  ∑ j, if i ∈ A j ∧ k * v j ≤ s then q j else 0
def large (q v : I → ℝ) (k s : ℝ) :=
  ∑ j, if s < k * v j then q j else 0
def highSet (A : I → Finset V) (v t p q : I → ℝ) (k s : ℝ)
    (δ : V → ℝ) (y : I → V → ℝ) :=
  univ.filter fun i => 4 * δ i * small A q v k s i < flow p t y s i
def probs (J : Finset V) (δ : V → ℝ) (s : ℝ) (i : V) :=
  if i ∈ J then min 1 (δ i / s) else 0
def cut (B : Finset V) (δ : V → ℝ) (a : ℝ) := B.filter (fun i => a < δ i)

omit [Fintype I] in
lemma left_nn (hp : ∀ j, 0 ≤ p j) (t : I → ℝ) (s : ℝ) (j) :
    0 ≤ left p t s j := by unfold left; split <;> simp [hp]
lemma LP.flow_nn (h : LP A v t q δ y d) (hp : ∀ j, 0 ≤ p j) (s i) :
    0 ≤ flow p t y s i :=
  sum_nonneg fun j _ => mul_nonneg (left_nn hp t s j) (h.pos j i)

omit [Fintype V] [DecidableEq V] in
lemma rep_cut (B : Finset V) (u : V → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    ∃ b ∈ insert (0:ℝ) (B.image u), cut B u a = cut B u b := by
  let S := (insert (0:ℝ) (B.image u)).filter fun b => b ≤ a
  have h : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self ..,ha⟩⟩
  refine ⟨S.max' h,(mem_filter.mp (S.max'_mem h)).1, filter_congr ?_⟩
  intro i hi
  refine ⟨lt_of_le_of_lt (mem_filter.mp (S.max'_mem h)).2,fun ht => ?_⟩
  by_contra! le
  exact ht.not_ge (le_max' S _ (mem_filter.mpr
    ⟨mem_insert_of_mem (mem_image_of_mem _ hi),le⟩))

lemma dot_mono (hp : ∀ j, 0 ≤ p j) {x z : I → ℝ} (h : ∀ j, x j ≤ z j) :
    dot p x ≤ dot p z := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hp j)
lemma dot_sub (p x z : I → ℝ) :
    dot p (fun i => x i - z i) = dot p x - dot p z := by simp [dot,mul_sub,sum_sub_distrib]
lemma dot_scale (p x : I → ℝ) (a : ℝ) :
    dot p (fun i => a*x i) = a * dot p x := by
  simp only [dot,mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..

omit [Fintype V] in
lemma layer_rows (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (u w : I → ℝ) (hu : ∀ j, 0 ≤ u j) (hw : ∀ j, 0 ≤ w j)
    (cover : ∀ a : ℝ, 0 ≤ a → ∃ E : Finset V, score A p q E ≤ 0 ∧
      (∀ j, a < u j → (A j ∩ E).Nonempty) ∧ (∀ j, (A j ∩ E).Nonempty → a < w j)) :
    dot p u ≤ dot q w := by
  let S := univ.image u ∪ univ.image w
  let G := fun a => dot p (fun j => min a (u j)) - dot q (fun j => min a (w j))
  have aux (a b : ℝ) (hab : a < b) : 0 ≤ a → G b ≤ G a := by
    refine subdivide S (fun c e => 0 ≤ c → G e ≤ G c) ?_ ?_ a b hab
    · intro c e f ce _ h₁ h₂ hc
      exact (h₂ (hc.trans ce.le)).trans (h₁ hc)
    intro c e ce hs hc
    obtain ⟨E,hE,h₁,h₂⟩ := cover c hc
    have l : dot p (fun j => min e (u j) - min c (u j)) ≤
        dot p (fun j => (e-c) * hit E (A j)) := by
      apply dot_mono hp
      intro j
      rcases le_or_gt (u j) c with ha | ha
      · rw [min_eq_right (ha.trans ce.le), min_eq_right ha, sub_self]
        exact mul_nonneg (sub_nonneg.mpr ce.le) (by unfold hit; split <;> norm_num)
      · rw [hit,ite_eq_left (h₁ j ha), mul_one,min_eq_left ha.le]
        exact sub_le_sub (min_le_left _ _) le_rfl
    have r : dot q (fun j => (e-c) * hit E (A j)) ≤
        dot q (fun j => min e (w j) - min c (w j)) := by
      apply dot_mono hq
      intro j
      unfold hit
      split
      · rename_i he
        have hd := (hs (w j) (mem_union_right _ (mem_image_of_mem w (mem_univ j)))).resolve_left (h₂ j he).not_ge
        rw [min_eq_left hd, min_eq_left (ce.le.trans hd), mul_one]
      · rw [mul_zero]; exact sub_nonneg.mpr (min_le_min_right _ ce.le)
    rw [dot_sub,dot_scale] at l
    rw [dot_sub,dot_scale] at r
    change dot p (fun i => hit E (A i)) - dot q (fun i => hit E (A i)) ≤ 0 at hE
    dsimp [G]
    linarith [mul_le_mul_of_nonneg_left (sub_nonpos.mp hE) (sub_nonneg.mpr ce.le)]
  let M := 1 + ∑ i, u i
  have hm : 0 < M := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hu i)
  have um (i) : min M (u i) = u i := min_eq_right
    ((single_le_sum (f := u) (fun j _ => hu j) (mem_univ i)).trans (le_add_of_nonneg_left one_pos.le))
  have g := aux 0 M hm le_rfl
  have z : G 0 = 0 := by simp [G,dot,min_eq_left (hu _),min_eq_left (hw _)]
  rw [z] at g
  dsimp [G] at g
  simp_rw [um] at g
  exact (sub_nonpos.mp g).trans (dot_mono hq fun i => min_le_right _ _)

def ThresholdsOK (A : I → Finset V) (p q : I → ℝ) (δ : V → ℝ) :=
  ∀ b, ∀ a ∈ insert (0:ℝ) ((A b).image δ), score A p q (cut (A b) δ a) ≤ 0

lemma row_price (w : Scales v t) (h : LP A v t q δ y d)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hs : s ∈ levels t)
    (ok : ThresholdsOK A p q (δ s)) (b : I) :
    (∑ i ∈ A b, flow p t y s i * δ s i) / v b ≤ ∑ c, q c * d s b c := by
  let g := fun j => (∑ i ∈ A b, y j i * δ s i) / v b
  have eq : (∑ i ∈ A b, flow p t y s i * δ s i) / v b = dot (left p t s) g := by
    simp only [flow,dot,g,Cube.sum_div,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  apply layer_rows (A:=A) (left_nn hp t s) hq g (d s b)
  · exact fun j => div_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (h.pos _ _) (h.delta s hs _)) (w.vpos b).le
  · exact h.dpos s hs b
  intro a ha
  refine ⟨cut (A b) (δ s) a, ?_, ?_, ?_⟩
  · obtain ⟨l,hl,he⟩ := rep_cut (A b) (δ s) a ha
    rw [he]
    apply le_trans _ (ok b l hl)
    unfold score
    refine sub_le_sub ?_ le_rfl
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by unfold hit; split <;> norm_num)
    unfold left
    split <;> simp [hp]
  · intro j hj
    by_contra hn
    have le : (∑ i ∈ A b, y j i * δ s i) ≤ v b * a := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (h.rows j b) ha)
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      by_cases hji : i ∈ A j
      · exact mul_le_mul_of_nonneg_left (le_of_not_gt fun hx =>
          hn ⟨i,mem_inter.mpr ⟨hji,mem_filter.mpr ⟨hi,hx⟩⟩⟩) (h.pos _ _)
      · simp [h.support j i hji]
    exact hj.not_ge ((div_le_iff₀ (w.vpos b)).mpr (by rwa [mul_comm a]))
  · rintro c ⟨i,hi⟩
    obtain ⟨hc,hi'⟩ := mem_inter.mp hi
    obtain ⟨hb,hδ⟩ := mem_filter.mp hi'
    exact hδ.trans_le (h.pair s hs b c i (mem_inter.mpr ⟨hb,hc⟩))

theorem drift_bound (w : Scales v t) (h : LP A v t q δ y d)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (ok : ∀ s ∈ levels t, ThresholdsOK A p q (δ s)) :
    ∑ s ∈ levels t, s * ∑ i, flow p t y s i * δ s i * price A q v i ≤ 2 := by
  refine le_trans ?_ h.budget
  refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (w.spos hs).le
  have e : (∑ i, flow p t y s i * δ s i * price A q v i) =
      ∑ b, q b * ((∑ i ∈ A b, flow p t y s i * δ s i) / v b) := by
    simp only [price, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [Cube.sum_div,mul_sum,← univ_inter (A b),← sum_ite_mem]
    apply sum_congr rfl
    intro i _
    simp only [univ_inter]
    split <;> ring
  rw [e]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (row_price w h hp hq hs (ok s hs) b) (hq b)

lemma flow_total (h : LP A v t q δ y d) (hp : ∀ j, 0 ≤ p j) :
    dot p v ≤ 8 * ∑ s ∈ levels t, ∑ i, flow p t y s i := by
  have eq (i) : ∑ s ∈ levels t, flow p t y s i = ∑ j, p j * y j i := by
    unfold flow
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp [left,ite_mul,show t j ∈ levels t from mem_image_of_mem _ (mem_univ _)]
  rw [sum_comm]
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (h.low j) (hp j)]
end Cube.Fit
end
end

/-! ## Coins -/
section
/-! Deterministic conditional expectations for the independent tests in §6. -/
open Finset
namespace Cube.Fit
variable {I V : Type} [Fintype I] [DecidableEq V] [Fintype V]

def row (B : Finset V) (u : V → ℚ) : ℚ := 1 - ∏ i ∈ B, (1 - u i)

def evalTest (A : I → Finset V) (p q : I → ℚ) (u : V → ℚ) : ℚ :=
  (∑ j, p j * row (A j) u) - ∑ j, q j * row (A j) u

def fixBit (A : I → Finset V) (p q : I → ℚ) (u : V → ℚ) (i : V) : V → ℚ :=
  let off := Function.update u i 0
  let on := Function.update u i 1
  if evalTest A p q off ≤ evalTest A p q on then on else off

def walk (A : I → Finset V) (p q : I → ℚ) (u : V → ℚ) (l : List V) : V → ℚ :=
  l.foldl (fixBit A p q) u

def round (A : I → Finset V) (p q : I → ℚ) (u : V → ℚ) (l : List V) : Finset V :=
  univ.filter fun i => walk A p q u l i = 1

variable {A : I → Finset V} {p q : I → ℚ} {u : V → ℚ} {l : List V}

omit [Fintype V] in
lemma row_mix (B : Finset V) (u : V → ℚ) (i : V) :
    row B u = (1 - u i) * row B (Function.update u i 0) +
      u i * row B (Function.update u i 1) := by
  have eq (s : Finset V) (hs : i ∉ s) (x : ℚ) :
      ∏ j ∈ s, (1 - Function.update u i x j) = ∏ j ∈ s, (1 - u j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun e => hs (e ▸ hj))]
  unfold row
  by_cases hi : i ∈ B
  · simp only [← mul_prod_erase B _ hi, Function.update_self,
       eq _ (notMem_erase i B)]
    ring
  · rw [eq B hi, eq B hi]
    ring

omit [Fintype V] in
lemma eval_mix (A : I → Finset V) (p q : I → ℚ) (u : V → ℚ) (i : V) :
    evalTest A p q u = (1 - u i) * evalTest A p q (Function.update u i 0) +
      u i * evalTest A p q (Function.update u i 1) := by
  have eq (c : I → ℚ) : (∑ j, c j * row (A j) u) =
      (1-u i) * (∑ j, c j * row (A j) (Function.update u i 0)) +
      u i * (∑ j, c j * row (A j) (Function.update u i 1)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [row_mix _ u i]
    ring
  unfold evalTest
  rw [eq p, eq q]
  ring

omit [Fintype V] in
lemma fixBit_ge (i : V) (h : 0 ≤ u i ∧ u i ≤ 1) :
    evalTest A p q u ≤ evalTest A p q (fixBit A p q u i) := by
  rw [eval_mix A p q u i]
  unfold fixBit
  dsimp
  split
  · rename_i e
    linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr h.2)]
  · rename_i e
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge e) h.1]

omit [Fintype V] in
lemma fixBit_choice (i : V) :
    fixBit A p q u i = Function.update u i 0 ∨
    fixBit A p q u i = Function.update u i 1 := by
  unfold fixBit
  dsimp
  split <;> simp

omit [Fintype V] in
lemma walk_correct (A : I → Finset V) (p q : I → ℚ) (l : List V)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    evalTest A p q u ≤ evalTest A p q (walk A p q u l) ∧
    ∀ i, i ∈ l ∨ u i = 0 ∨ u i = 1 →
      walk A p q u l i = 0 ∨ walk A p q u l i = 1 := by
  induction l generalizing u with
  | nil => simp [walk]
  | cons i l ih =>
    let w := fixBit A p q u i
    have h (j : V) : w j = 0 ∨ w j = 1 ∨ (j ≠ i ∧ w j = u j) := by
      unfold w
      rcases fixBit_choice (A:=A) (p:=p) (q:=q) (u:=u) i with e | e <;>
        rw [e] <;> by_cases hj : j = i <;> simp [hj]
    have hw (j) : 0 ≤ w j ∧ w j ≤ 1 := by
      rcases h j with e|e|⟨_,e⟩ <;> simp [e,hu j]
    have t := ih hw
    refine ⟨(fixBit_ge i (hu i)).trans t.1, fun j hj => t.2 j ?_⟩
    rcases h j with e|e|⟨hne,e⟩
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
    · rw [e]; simpa [hne] using hj

lemma row_at_end (B : Finset V) (hu : ∀ i, u i = 0 ∨ u i = 1) :
    (row B u : ℝ) = hit (univ.filter fun i => u i = 1) B := by
  unfold row hit
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    obtain ⟨hb, ha⟩ := mem_inter.mp hi
    rw [prod_eq_zero hb (sub_eq_zero.mpr (mem_filter.mp ha).2.symm)]
    norm_num
  · rename_i h
    have e (i) (hi : i ∈ B) : 1 - u i = 1 := by
      rcases hu i with hu|hu
      · simp [hu]
      · exact (h ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,hu⟩⟩⟩).elim
    rw [prod_eq_one e]
    norm_num

omit [Fintype V] [DecidableEq V] in
lemma eval_cast (A : I → Finset V) (p q : I → ℚ) (u : V → ℚ) :
    (evalTest A p q u : ℝ) =
    tests A (fun j => (p j : ℝ)) (fun j => (q j : ℝ)) (fun i => (u i : ℝ)) := by
  simp only [evalTest, row, tests, Rat.cast_mul, Rat.cast_sum, Rat.cast_prod,
    Rat.cast_sub, Rat.cast_one]

theorem round_ge (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hl : ∀ i, i ∈ l) :
    tests A (fun j => (p j : ℝ)) (fun j => (q j : ℝ)) (fun i => (u i : ℝ)) ≤
    score A (fun j => (p j : ℝ)) (fun j => (q j : ℝ)) (round A p q u l) := by
  obtain ⟨h, h'⟩ := walk_correct A p q l hu
  rw [← eval_cast]
  refine (Rat.cast_le.mpr h).trans ?_
  have e := fun B => row_at_end B (fun i => h' i (Or.inl (hl i)))
  simp only [evalTest, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, e, score, round]
  exact le_rfl
end Cube.Fit
end

/-! ## CoinCost -/
section
/-!
A charged exact-arithmetic model for §6's second test. Each rational load,
arithmetic operation and comparison has unit arithmetic charge. A comparison
can use the two cross products. At bit budget b we allow magnitudes up to 2^b
for each signed numerator and positive denominator (one extra magnitude bit).
The bit charge is defined separately below. Tables and finite row enumerations
are explicit input, with indexed reads and writes. The bound concerns the
rounding phase given the probabilities, not obtaining the LP solution.
-/
namespace Cube.Fit.Coin
open Finset

def Small (b : ℕ) (x : ℚ) := x.num.natAbs ≤ 2^b ∧ x.den ≤ 2^b

variable {x y : ℚ} {a b c : ℕ}

lemma Small.mono (hx : Small a x) (h : a ≤ c) : Small c x := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact ⟨hx.1.trans hp,hx.2.trans hp⟩

lemma small0 : Small b 0 := by
  simp [Small, Nat.one_le_pow]
lemma small1 : Small b 1 := by
  simp [Small, Nat.one_le_pow]

lemma cross (hx : Small a x) (hy : Small b y) :
    (x.num * (y.den:ℤ)).natAbs ≤ 2^(a+b) := by
  rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
  exact Nat.mul_le_mul hx.1 hy.2

lemma Small.add (hx : Small a x) (hy : Small b y) : Small (a+b+1) (x+y) := by
  have ea := cross hx hy
  have eb := cross hy hx
  rw [Nat.add_comm b a] at eb
  constructor
  · rw [Rat.num_add, pow_succ, Nat.mul_two]
    exact (Int.natAbs_ediv_le_natAbs ..).trans
      ((Int.natAbs_add_le ..).trans (Nat.add_le_add ea eb))
  · rw [Rat.den_add, pow_succ, Nat.mul_two, pow_add]
    exact (Nat.div_le_self ..).trans ((Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_add_right ..))

lemma Small.sub (hx : Small a x) (hy : Small b y) : Small (a+b+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add (show Small b (-y) by simpa [Small] using hy)

lemma Small.mul (hx : Small a x) (hy : Small b y) : Small (a+b+1) (x*y) := by
  apply Small.mono (a := a+b) _ (Nat.le_succ _)
  constructor
  · rw [Rat.mul_num,pow_add]
    apply (Int.natAbs_ediv_le_natAbs ..).trans
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hx.1 hy.1
  · rw [Rat.mul_den,pow_add]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul hx.2 hy.2)

/-- A simultaneous interpretation of a rational expression and its cost.
The width bound accumulates one unit of carry for each binary operation.
It is monotone up the computation tree, including all subexpressions. -/
@[ext] structure Meter where
  val : ℚ
  ops : ℕ
  width : ℕ

def read (b : ℕ) (x : ℚ) : Meter := ⟨x,1,b⟩
def join (f : ℚ → ℚ → ℚ) (x y : Meter) : Meter :=
  ⟨f x.val y.val, x.ops + y.ops + 1, x.width + y.width + 1⟩

instance joinComm {f : ℚ → ℚ → ℚ} [h : Std.Commutative f] :
    Std.Commutative (join f) := by
  constructor
  intro a b
  ext <;> simp only [join]
  · exact h.comm _ _
  all_goals omega

instance joinAssoc {f : ℚ → ℚ → ℚ} [h : Std.Associative f] :
    Std.Associative (join f) := by
  constructor
  intro a b c
  ext <;> simp only [join]
  · exact h.assoc _ _ _
  all_goals omega

def Safe (b : ℕ) (z : Meter) := Small z.width z.val ∧ z.width ≤ (b+1)*z.ops
lemma safe_read (hx : Small b x) : Safe b (read b x) :=
  ⟨hx,by simp [read]⟩

lemma safe_join {x y : Meter} {f : ℚ → ℚ → ℚ}
    (h : ∀ {a b : ℕ} {r s : ℚ}, Small a r → Small b s → Small (a+b+1) (f r s))
    (hx : Safe b x) (hy : Safe b y) : Safe b (join f x y) := by
  refine ⟨h hx.1 hy.1, ?_⟩
  simp only [join,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add (Nat.add_le_add hx.2 hy.2) (by omega)

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]

def misses (b : ℕ) (u : V → ℚ) (B : Finset V) : Meter :=
  B.fold (join (· * ·)) (read b 1) (fun i => join (· - ·) (read b 1) (read b (u i)))

def rowCost (b : ℕ) (u : V → ℚ) (B : Finset V) : Meter :=
  join (· - ·) (read b 1) (misses b u B)

def costSum (b : ℕ) (A : I → Finset V) (p : I → ℚ) (u : V → ℚ) (J : Finset I) : Meter :=
  J.fold (join (· + ·)) (read b 0)
    fun j => join (· * ·) (read b (p j)) (rowCost b u (A j))

def costTest (b : ℕ) (A : I → Finset V) (p q : I → ℚ) (u : V → ℚ) : Meter :=
  join (· - ·) (costSum b A p u univ) (costSum b A q u univ)

def testOps (A : I → Finset V) := 3 + 2*∑ j, (6+4*(A j).card)
variable {A : I → Finset V} {p q : I → ℚ} {u : V → ℚ} {l : List V}

omit [Fintype V] in
lemma misses_check (hu : ∀ i, Small b (u i)) (B : Finset V) :
    (misses b u B).val = ∏ i ∈ B, (1-u i) ∧
    (misses b u B).ops = 1 + 4*B.card ∧ Safe b (misses b u B) := by
  induction B using Finset.induction_on with
  | empty => simp [misses, read, Safe,small1]
  | @insert i B hi ih =>
    unfold misses at *
    rw [fold_insert hi, prod_insert hi,card_insert_of_notMem hi]
    refine ⟨?_,?_,safe_join Small.mul (safe_join Small.sub (safe_read small1)
      (safe_read (hu i))) ih.2.2⟩
    · exact congrArg ((1-u i) * ·) ih.1
    · have h := ih.2.1
      simp only [join,read] at h ⊢
      omega

omit [Fintype V] in
lemma row_check (hu : ∀ i, Small b (u i)) (B : Finset V) :
    (rowCost b u B).val = row B u ∧
    (rowCost b u B).ops = 3 + 4*B.card ∧ Safe b (rowCost b u B) := by
  obtain ⟨h,e,s⟩ := misses_check hu B
  exact ⟨congrArg ((1:ℚ) - ·) h, by simp only [rowCost,join,read,e];omega,
    safe_join Small.sub (safe_read small1) s⟩

omit [Fintype I] [Fintype V] in
lemma sum_check (A : I → Finset V) (hp : ∀ j, Small b (p j))
    (hu : ∀ i, Small b (u i)) (J : Finset I) :
    (costSum b A p u J).val = (∑ j ∈ J, p j * row (A j) u) ∧
    (costSum b A p u J).ops = 1 + ∑ j ∈ J, (6+4*(A j).card) ∧
    Safe b (costSum b A p u J) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [costSum,read,Safe,small0]
  | @insert j J hj ih =>
    obtain ⟨h,e,s⟩ := row_check hu (A j)
    unfold costSum at *
    rw [fold_insert hj, sum_insert hj,sum_insert hj]
    refine ⟨?_,?_,safe_join Small.add (safe_join Small.mul (safe_read (hp j)) s) ih.2.2⟩
    · have t := ih.1
      simp only [join,read] at t ⊢
      rw [h,t]
    · have t := ih.2.1
      simp only [join,read] at t ⊢
      omega

omit [Fintype V] in
theorem test_check (A : I → Finset V) (hp : ∀ j, Small b (p j))
    (hq : ∀ j, Small b (q j)) (hu : ∀ i, Small b (u i)) :
    (costTest b A p q u).val = evalTest A p q u ∧
    (costTest b A p q u).ops = testOps A ∧
    Safe b (costTest b A p q u) := by
  obtain ⟨h₁,e₁,s₁⟩ := sum_check A hp hu univ
  obtain ⟨h₂,e₂,s₂⟩ := sum_check A hq hu univ
  have h : (costTest b A p q u).val = evalTest A p q u := congrArg₂ (· - ·) h₁ h₂
  have e : (costTest b A p q u).ops = testOps A := by
    simp only [costTest,join,e₁,e₂,testOps]
    omega
  exact ⟨h,e,safe_join Small.sub s₁ s₂⟩

def maxTest (n m : ℕ) := 3 + 2*m*(6 + 4*n)

omit [DecidableEq V] in
lemma test_le (A : I → Finset V) : testOps A ≤ maxTest (Fintype.card V) (Fintype.card I) := by
  have h : (∑ j, (6+4*(A j).card)) ≤ ∑ _j : I, (6+4*Fintype.card V) := by
    exact sum_le_sum fun j _ => Nat.add_le_add_left (Nat.mul_le_mul_left 4 (card_le_univ (A j))) 6
  rw [sum_const,card_univ,smul_eq_mul] at h
  unfold testOps maxTest
  rw [mul_assoc 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 3

/-- Row access uses indexed tables. The two tentative writes, comparison,
    and committing the chosen entry cost four instructions per coordinate. -/
structure Trace (V : Type) where
  state : V → ℚ
  ops : ℕ
  peak : ℕ

def trace (b : ℕ) (A : I → Finset V) (p q : I → ℚ) (u : V → ℚ) :
    List V → Trace V
  | [] => ⟨u, 0, b⟩
  | i :: l =>
    let off := Function.update u i 0
    let on := Function.update u i 1
    let x := costTest b A p q off
    let y := costTest b A p q on
    let t := trace b A p q (if x.val ≤ y.val then on else off) l
    ⟨t.state, x.ops+y.ops+4+t.ops, max (x.width+y.width+1) t.peak⟩

/-- Maximum required width includes the cross products of both score
    numerator/denominator pairs in the comparison. -/
def widthBound (b n m : ℕ) := 2*((b+1)*maxTest n m)+1

omit [Fintype V] in
lemma update_small (hu : ∀ i, Small b (u i)) (i : V) (hx : Small b x) (j : V) :
    Small b (Function.update u i x j) := by
  by_cases h : j = i
  · simpa [h] using hx
  · simpa [h] using hu j

lemma trace_check (A : I → Finset V) (hp : ∀ j, Small b (p j))
    (hq : ∀ j, Small b (q j)) (hu : ∀ i, Small b (u i)) (l : List V) :
    (trace b A p q u l).state = walk A p q u l ∧
    (trace b A p q u l).ops = l.length * (2*testOps A+4) ∧
    (trace b A p q u l).peak ≤ widthBound b (Fintype.card V) (Fintype.card I) := by
  induction l generalizing u with
  | nil =>
    have h : b ≤ widthBound b (Fintype.card V) (Fintype.card I) := by
      unfold widthBound maxTest
      nlinarith [Nat.zero_le ((b+1)*(2*Fintype.card I*(6+4*Fintype.card V)))]
    simp [trace,walk,h]
  | cons i l ih =>
    let off := Function.update u i 0
    let on := Function.update u i 1
    have h0 := update_small hu i small0
    have h1 := update_small hu i small1
    have hf (j) : Small b (fixBit A p q u i j) := by
      rcases fixBit_choice (A:=A) (p:=p) (q:=q) (u:=u) i with e | e
      · rw [e]; exact h0 j
      · rw [e]; exact h1 j
    obtain ⟨hs,ho,hb⟩ := ih hf
    obtain ⟨v0, o0, s0⟩ := test_check A hp hq h0
    obtain ⟨v1, o1, s1⟩ := test_check A hp hq h1
    have hw : (costTest b A p q off).width + (costTest b A p q on).width + 1 ≤
        widthBound b (Fintype.card V) (Fintype.card I) := by
      have e0 := (s0.2.trans (Nat.mul_le_mul_left (b+1) (o0.le.trans (test_le A))))
      have e1 := (s1.2.trans (Nat.mul_le_mul_left (b+1) (o1.le.trans (test_le A))))
      unfold widthBound off on
      omega
    simp only [trace, v0, v1, o0, o1, List.length_cons]
    change (trace b A p q (fixBit A p q u i) l).state = walk A p q (fixBit A p q u i) l ∧
      testOps A + testOps A + 4 + (trace b A p q (fixBit A p q u i) l).ops =
        (l.length+1)*(2*testOps A+4) ∧ _
    refine ⟨hs,?_,max_le hw hb⟩
    rw [ho]
    ring

structure Output (V : Type) where
  answer : Finset V
  ops : ℕ
  peak : ℕ

/-- After one pass, filter the n final entries, charging a read,
    a comparison and a result write per entry. -/
def measured (b : ℕ) (A : I → Finset V) (p q : I → ℚ) (u : V → ℚ) (l : List V) :
    Output V :=
  let t := trace b A p q u l
  ⟨univ.filter (fun i => t.state i = 1),t.ops+3*Fintype.card V,t.peak⟩

def arithmeticBound (n m k : ℕ) := k*(2*maxTest n m+4) + 3*n

/-- Bit tariff of the charged rational-register model. This explicitly prices
    bounded exact arithmetic and comparison separately from the unit-cost
    arithmetic count. It makes no claim about the Lean runtime. -/
def tariff (w : ℕ) := 64*(w+2)^3

def bitBound (b n m k : ℕ) :=
  arithmeticBound n m k * tariff (widthBound b n m)

theorem round_cost (A : I → Finset V) (hp : ∀ j, Small b (p j))
    (hq : ∀ j, Small b (q j)) (hu : ∀ i, Small b (u i)) (l : List V) :
    let t := measured b A p q u l
    let n := Fintype.card V
    let m := Fintype.card I
    t.answer = Cube.Fit.round A p q u l ∧
    t.ops = l.length * (2*testOps A+4) + 3*n ∧
    t.ops ≤ arithmeticBound n m l.length ∧
    t.peak ≤ widthBound b n m ∧
    t.ops * tariff t.peak ≤ bitBound b n m l.length := by
  obtain ⟨hs,ho,hb⟩ := trace_check A hp hq hu l
  have h : (measured b A p q u l).ops ≤
      arithmeticBound (Fintype.card V) (Fintype.card I) l.length := by
    simp only [measured,ho,arithmeticBound]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (test_le A)) _)) _
  refine ⟨?_,?_,h,hb,Nat.mul_le_mul h (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hb 2) 3))⟩
  · simp [measured,hs,Cube.Fit.round]
  · simp [measured,ho]

end Cube.Fit.Coin
end

/-! ## Recover -/
section
/-! ## Retained cuts, exact duality, and the interior margin of §7 -/
noncomputable section
open Finset
namespace Cube.Fit
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

namespace Recovery
variable {rows : I → Finset V}
abbrev Pair (I : Type) := (I → ℝ) × (I → ℝ)

def gap (a b : I → ℝ) (z : Pair I) := dot z.1 a - dot z.2 b
def ok (rows : I → Finset V) (S : Finset (Finset V)) (z : Pair I) : Prop :=
  (∀ A, 0 ≤ z.1 A) ∧ (∀ A, 0 ≤ z.2 A) ∧ ∀ E ∈ S, gap (fun i => hit E (rows i)) (fun i => hit E (rows i)) z ≤ 0

def mix (c d : ℝ) (x y : Pair I) : Pair I :=
  (fun i => c*x.1 i + d*y.1 i, fun i => c*x.2 i + d*y.2 i)

lemma gap_mix (a b : I → ℝ) (c d : ℝ) (x y : Pair I) :
    gap a b (mix c d x y) = c*gap a b x + d*gap a b y := by
  simp only [gap, mix, dot, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

omit [Fintype V] in
lemma ok_mix {S : Finset (Finset V)} {x y : Pair I} (hx : ok rows S x) (hy : ok rows S y)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) : ok rows S (mix c d x y) := by
  refine ⟨fun A => add_nonneg (mul_nonneg hc (hx.1 A)) (mul_nonneg hd (hy.1 A)),
    fun A => add_nonneg (mul_nonneg hc (hx.2.1 A)) (mul_nonneg hd (hy.2.1 A)), ?_⟩
  intro E he
  rw [gap_mix]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (hx.2.2 E he))
    (mul_nonpos_of_nonneg_of_nonpos hd (hy.2.2 E he))

lemma gap_shift (a b g : I → ℝ) (c : ℝ) (x : Pair I) :
    gap (fun i => a i - c*g i) (fun i => b i - c*g i) x =
    gap a b x - c * gap g g x := by
  unfold gap
  simp only [dot,mul_sub,sum_sub_distrib,mul_left_comm _ c,← mul_sum]
  ring

omit [Fintype V] in
/-- Eliminate one hitting constraint. The chosen weight satisfies every
    lower and upper bound by mixing two dual certificates. -/
theorem eliminate {a b : I → ℝ} {S : Finset (Finset V)} {E : Finset V}
    (h : ∀ z, ok rows (insert E S) z → gap a b z ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z, ok rows S z → gap a b z ≤ c * gap (fun i => hit E (rows i)) (fun i => hit E (rows i)) z := by
  let g := fun i => hit E (rows i)
  let d := gap g g
  have neg (z) (hz : ok rows S z) (hd : d z ≤ 0) : gap a b z ≤ 0 := by
    apply h
    refine ⟨hz.1,hz.2.1,?_⟩
    intro F hF
    rcases mem_insert.mp hF with rfl|hF
    · exact hd
    · exact hz.2.2 F hF
  by_cases he : ∃ i, (rows i ∩ E).Nonempty
  case neg =>
    refine ⟨0,le_rfl,fun z hz => ?_⟩
    rw [zero_mul]
    apply neg z hz
    push Not at he
    simp [d,g,gap,hit,he,dot]
  obtain ⟨i,hi⟩ := he
  let L : Set ℝ := insert 0 {r | ∃ x, ok rows S x ∧ 0 < d x ∧ gap a b x / d x = r}
  have h0 : (0:ℝ) ∈ L := Set.mem_insert _ _
  have bound (y) (hy : ok rows S y) (dy : d y < 0) : ∀ r ∈ L, r ≤ gap a b y / d y := by
    intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | ⟨x,hx,dx,rfl⟩
    · exact div_nonneg_of_nonpos (neg y hy dy.le) dy.le
    have hm : d (mix (-d y) (d x) x y) ≤ 0 := by
      change gap g g _ ≤ _
      rw [gap_mix]
      change -d y * d x + d x * d y ≤ 0
      exact le_of_eq (by ring)
    have hh := neg _ (ok_mix hx hy (neg_nonneg.mpr dy.le) dx.le) hm
    rw [gap_mix] at hh
    rw [le_div_iff_of_neg dy, div_mul_eq_mul_div, le_div_iff₀ dx]
    linarith
  have hb : BddAbove L := by
    classical
    let z : Pair I := (fun _ => 0, fun A => if A = i then 1 else 0)
    have hz : ok rows S z := by
      refine ⟨fun _ => le_rfl, fun _ => by dsimp [z]; split <;> norm_num, ?_⟩
      intro F _
      simp [gap,dot,z,ite_mul]
      unfold hit
      split <;> norm_num
    have hd : d z < 0 := by simp [d,g,gap,dot,z,ite_mul]; simp [hit,hi]
    exact ⟨_,fun _ hr => bound z hz hd _ hr⟩
  refine ⟨sSup L, le_csSup hb h0, fun z hz => ?_⟩
  change gap a b z ≤ sSup L * d z
  rcases lt_trichotomy (d z) 0 with h₁|h₁|h₁
  · exact (le_div_iff_of_neg h₁).mp (csSup_le ⟨0,h0⟩ (bound z hz h₁))
  · rw [h₁,mul_zero]
    exact neg z hz h₁.le
  · exact (div_le_iff₀ h₁).mp (le_csSup hb (Set.mem_insert_of_mem _
      (show gap a b z / d z ∈ {r | ∃ x, ok rows S x ∧ 0 < d x ∧ gap a b x / d x = r}
        from ⟨z,hz,h₁,rfl⟩)))

theorem cover_dual (a b : I → ℝ) (S : Finset (Finset V))
    (h : ∀ z, ok rows S z → gap a b z ≤ 0) :
    ∃ w : Finset V → ℝ, (∀ E, 0 ≤ w E) ∧ (∀ E, E ∉ S → w E = 0) ∧
      ∀ A, a A ≤ coverage w (rows A) ∧ coverage w (rows A) ≤ b A := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun A => ?_⟩
    let v := fun B => if B = A then (1:ℝ) else 0
    have hn (B) : 0 ≤ v B := by unfold v; split <;> norm_num
    have l := h (v,fun _ => 0) ⟨hn,fun _ => le_rfl,by simp⟩
    have r := h (fun _ => 0,v) ⟨fun _ => le_rfl,hn,by simp⟩
    simpa [gap,dot,coverage,v,ite_mul] using And.intro l r
  | @insert E S _ ih =>
    obtain ⟨c,hc,hz⟩ := eliminate h
    obtain ⟨w,hw,hw0,hw'⟩ := ih (fun A => a A - c * hit E (rows A)) (fun A => b A - c * hit E (rows A))
      (fun z hq => by rw [gap_shift]; exact sub_nonpos.mpr (hz z hq))
    refine ⟨fun F => w F + if F = E then c else 0,
      fun F => add_nonneg (hw F) (by split; exact hc; exact le_rfl), ?_, fun A => ?_⟩
    · intro F hF
      simp only [mem_insert,not_or] at hF
      simp [hF.1,hw0 F hF.2]
    simp only [coverage,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    have ⟨l,r⟩ := hw' A
    unfold coverage at l r
    constructor <;> linarith


end Recovery

def Region (A : I → Finset V) (v : I → ℝ) (k : ℝ) (S : Finset (Finset V))
    (p q : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧ 78*k ≤ dot p v ∧ dot q v ≤ 1 ∧
    ∀ E ∈ S, score A p q E ≤ 0

/-- The source's explicit radius. Here λ = 1/200 and b = 1/(4∑v). -/
def radius (v : I → ℝ) : ℝ :=
  let F := ∑ i, v i
  min (1/200 * (1/(4*F)) / (4*Fintype.card I)) (1/200 / (4*F))

def HasBox (A : I → Finset V) (v : I → ℝ) (k : ℝ) (S : Finset (Finset V)) : Prop :=
  ∃ p q : I → ℝ, ∀ x y : I → ℝ, (∀ i, |x i - p i| ≤ radius v) →
    (∀ i, |y i - q i| ≤ radius v) → Region A v k S x y

variable {A : I → Finset V} {v p q : I → ℝ} {k a : ℝ} {S : Finset (Finset V)}

omit [Fintype V] in
lemma mass_order (hall : ∃ E ∈ S, ∀ i, (A i ∩ E).Nonempty)
    (hs : ∀ E ∈ S, score A p q E ≤ 0) : ∑ i, p i ≤ ∑ i, q i := by
  obtain ⟨E,hE,h⟩ := hall
  simpa [score,hit,h,sub_nonpos] using hs E hE

omit [Fintype V] in
lemma cost_positive (hv : ∀ i, 0 < v i) (hall : ∃ E ∈ S, ∀ i, (A i ∩ E).Nonempty)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ E ∈ S, score A p q E ≤ 0)
    (h : 0 < dot p v) : 0 < dot q v := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < p i := by
    by_contra! hn
    have ez : p = fun _ => 0 := funext fun i => le_antisymm (hn i) (hp i)
    simp [ez,dot] at h
  have pos : 0 < ∑ j, q j := hi.trans_le
    ((single_le_sum (f:=p) (fun j _ => hp j) (mem_univ i)).trans (mass_order hall hs))
  obtain ⟨j,hj⟩ : ∃ j, 0 < q j := by
    by_contra! hn
    exact pos.not_ge (sum_nonpos fun j _ => hn j)
  exact (mul_pos hj (hv j)).trans_le (single_le_sum (f:=fun i => q i * v i)
    (fun i _ => mul_nonneg (hq i) (hv i).le) (mem_univ j))

omit [Fintype V] in
theorem region_bound (ha : 0 < a) (hv : ∀ i, a ≤ v i)
    (hall : ∃ E ∈ S, ∀ i, (A i ∩ E).Nonempty)
    (h : Region A v k S p q) : ∀ i, p i ≤ 1/a ∧ q i ≤ 1/a := by
  obtain ⟨hp,hq,_,hc,hs⟩ := h
  have m : ∑ i, q i ≤ 1/a := by
    rw [le_div_iff₀ ha,sum_mul]
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (hq i)).trans hc
  intro i
  exact ⟨(single_le_sum (f:=p) (fun j _ => hp j) (mem_univ i)).trans
    ((mass_order hall hs).trans m),
    (single_le_sum (f:=q) (fun j _ => hq j) (mem_univ i)).trans m⟩

theorem restricted_farkas (h : ∀ p q : I → ℝ,
    (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∀ E ∈ S, score A p q E ≤ 0) →
      dot p v ≤ k * dot q v) : Traces A v k S := by
  apply Recovery.cover_dual v (fun i => k * v i) S
  intro z hz
  have he : dot z.2 (fun i => k * v i) = k * dot z.2 v := by
    simp only [dot, mul_left_comm _ k, ← mul_sum]
  rw [Recovery.gap,he]
  exact sub_nonpos.mpr (h z.1 z.2 hz.1 hz.2.1 hz.2.2)

theorem normalized_dual (hv : ∀ i, 0 < v i) (hk : 0 ≤ k)
    (hall : ∃ E ∈ S, ∀ i, (A i ∩ E).Nonempty) (fail : ¬Traces A v k S) :
    ∃ p q : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      k < dot p v ∧ dot q v = 1 ∧ ∀ E ∈ S, score A p q E ≤ 0 := by
  by_contra! hn
  apply fail
  apply restricted_farkas
  intro p q hp hq hs
  by_contra! bad
  have qnn : 0 ≤ dot q v := sum_nonneg (fun i _ => mul_nonneg (hq i) (hv i).le)
  have cq := cost_positive hv hall hp hq hs ((mul_nonneg hk qnn).trans_lt bad)
  let c := (dot q v)⁻¹
  have cp : 0 < c := inv_pos.mpr cq
  have pp : k < dot (fun i => c*p i) v := by
    have eq : dot (fun i => c*p i) v = c * dot p v := by
      simp only [dot,mul_assoc,← mul_sum]
    rw [eq, show c = (dot q v)⁻¹ from rfl,inv_mul_eq_div,lt_div_iff₀ cq]
    exact bad
  have qq : dot (fun i => c*q i) v = 1 := by
    simp only [dot,mul_assoc,← mul_sum]
    exact inv_mul_cancel₀ cq.ne'
  obtain ⟨E,hE,he⟩ := hn (fun i => c*p i) (fun i => c*q i)
    (fun i => mul_nonneg cp.le (hp i)) (fun i => mul_nonneg cp.le (hq i)) pp qq
  simp only [score,mul_assoc,← mul_sum,← mul_sub] at he
  exact he.not_ge (mul_nonpos_of_nonneg_of_nonpos cp.le (hs E hE))

theorem radius_pos [Nonempty I] (hv : ∀ i, 0 < v i) : 0 < radius v := by
  have hf : 0 < ∑ i, v i := sum_pos (fun i _ => hv i) univ_nonempty
  have hm : 0 < Fintype.card I := Fintype.card_pos
  unfold radius
  dsimp only
  exact lt_min (by positivity) (by positivity)

omit [Fintype V] in
/-- A strictly overlarge normalized dual witness yields a full closed box.
The perturbation of each individual coordinate is charged to its own
primed weight. This even covers tests disjoint from all rows. -/
theorem interior_box [Nonempty I] (hv : ∀ i, 0 < v i) (hk : 1 ≤ k)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpv : 79*k < dot p v) (hqv : dot q v = 1) (hs : ∀ E ∈ S, score A p q E ≤ 0) :
    HasBox A v k S := by
  let F := ∑ i, v i
  let u := 1/200 * (1/(4*F))
  have hf : 0 < F := sum_pos (fun i _ => hv i) univ_nonempty
  have hu : 0 < u := by unfold u; positivity
  have hm : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos (α:=I))
  have hr : radius v ≤ u / 4 := by
    exact (min_le_left _ _).trans
      (div_le_div_of_nonneg_left hu.le (by norm_num) (by linarith))
  have uf : u * F = 1/800 := by
    unfold u
    field_simp
    ring
  refine ⟨fun i => 199/200 * p i + u, fun i => 199/200 * q i + 2*u,?_⟩
  intro x y hx hy
  have xbounds (i) : 199/200 * p i ≤ x i ∧ x i ≤ 199/200 * p i + (3/2)*u := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ((hx i).trans hr)
    constructor <;> linarith
  have ybounds (i) : 199/200 * q i + (3/2)*u ≤ y i ∧ y i ≤ 199/200 * q i + 3*u := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ((hy i).trans hr)
    constructor <;> linarith
  refine ⟨fun i => (mul_nonneg (by norm_num) (hp i)).trans (xbounds i).1,fun i =>
      (add_nonneg (mul_nonneg (by norm_num) (hq i)) (by positivity)).trans (ybounds i).1,
      ?_,?_,?_⟩
  · have l : 199/200 * dot p v ≤ dot x v := by
      unfold dot
      rw [mul_sum]
      exact sum_le_sum fun i _ => by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (xbounds i).1 (hv i).le
    linarith
  · have l : dot y v ≤ ∑ i, (199/200 * q i + 3*u)*v i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ybounds i).2 (hv i).le
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum] at l
    change dot y v ≤ 199/200 * dot q v + 3*(u*F) at l
    linarith
  · intro E he
    let z := fun i => hit E (A i)
    have hz (i) : 0 ≤ z i := by unfold z hit; split <;> norm_num
    have cmp (i) : x i * z i - y i * z i ≤ 199/200 * (p i * z i - q i * z i) := by
      rw [← sub_mul, ← sub_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [(xbounds i).2,(ybounds i).1]) (hz i)
    have h := sum_le_sum (s:=univ) (fun i _ => cmp i)
    rw [sum_sub_distrib,← mul_sum,sum_sub_distrib] at h
    exact h.trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hs E he))

/-- The retained-test recovery implication of §7. -/
theorem recover [Nonempty I] (hv : ∀ i, 0 < v i) (hk : 1 ≤ k)
    (hall : ∃ E ∈ S, ∀ i, (A i ∩ E).Nonempty) (small : ¬HasBox A v k S) :
    Traces A v (79*k) S := by
  by_contra fail
  obtain ⟨p,q,hp,hq,hpv,hqv,hs⟩ :=
    normalized_dual hv (by linarith : 0 ≤ 79*k) hall fail
  exact small (interior_box hv hk hp hq hpv hqv hs)

end Cube.Fit
end
end

/-! ## Flags -/
section
/-! ## Independent tests with rational inclusion probabilities -/
noncomputable section
open Finset
namespace Cube.Fit
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
  {A : I → Finset V} {v t p q : I → ℝ} {k s : ℝ}
  {δ : ℝ → V → ℝ} {y : I → V → ℝ} {d : ℝ → I → I → ℝ}

lemma five_eighths {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    5/8*x ≤ 1 - Real.exp (-x) := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [sum_range_succ,Nat.factorial] at h
  have hl : 1 ≤ (1-5/8*x) * Real.exp x := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1-5/8*x))
    linarith [mul_le_mul_of_nonneg_left h1 hx,
      mul_le_mul_of_nonneg_left h1 (sq_nonneg x),mul_le_mul_of_nonneg_left h1 (pow_nonneg hx 3)]
  rw [Real.exp_neg,← one_div]
  linarith [(div_le_iff₀ (Real.exp_pos x)).mpr hl]

def chance (u : V → ℝ) (B : Finset V) := 1 - ∏ i ∈ B, (1-u i)

omit [DecidableEq V] [Fintype V] in
lemma chance_cap {u : V → ℝ} (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (B : Finset V) :
    chance u B ≤ 1 :=
  sub_le_self _ (prod_nonneg fun i _ => sub_nonneg.mpr (hu i).2)

omit [DecidableEq V] [Fintype V] in
lemma chance_sub {u : V → ℝ} (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (B : Finset V) :
    chance u B ≤ ∑ i ∈ B, u i := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [chance]
  | @insert i B he ih =>
    have h : ∏ j ∈ B, (1-u j) ≤ 1 := by
      simpa using (prod_le_prod₀ (s:=B) (f:=fun j => 1-u j) (g:=fun _ => 1)
        (fun j _ => sub_nonneg.mpr (hu j).2) (fun j _ => sub_le_self _ (hu j).1))
    unfold chance at *
    rw [prod_insert he,sum_insert he]
    linarith [mul_le_mul_of_nonneg_left h (hu i).1]

omit [Fintype V] in
lemma probs_ok (J : Finset V) {e : V → ℝ} (he : ∀ i, 0 ≤ e i) (hs : 0 < s) (i) :
    0 ≤ probs J e s i ∧ probs J e s i ≤ 1 := by
  unfold probs
  split
  · exact ⟨le_min zero_le_one (div_nonneg (he i) hs.le),min_le_left ..⟩
  · simp

lemma chance_low (w : Scales v t) (h : LP A v t q δ y d)
    (hs : s ∈ levels t) (J : Finset V) (j : I) (hj : t j = s) :
    5/8*(∑ i ∈ J, y j i / s) ≤ chance (probs J (δ s) s) (A j) := by
  have sp := w.spos hs
  have hl : ∑ i ∈ J, y j i / s ≤ 1 := by
    rw [← Cube.sum_div,div_le_one sp]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (fun i _ _ => h.pos j i)).trans ((h.high j).trans hj.le)
  apply le_trans (five_eighths (sum_nonneg fun i _ => div_nonneg (h.pos j i) sp.le) hl)
  apply sub_le_sub_left
  have eq : ∑ i ∈ J, y j i/s = ∑ i ∈ A j, if i ∈ J then y j i/s else 0 := by
    rw [sum_ite_mem, inter_comm]
    refine (sum_subset inter_subset_left ?_).symm
    intro i hi h'
    simp [h.support j i (fun hji => h' (mem_inter.mpr ⟨hi,hji⟩))]
  rw [eq,← sum_neg_distrib,Real.exp_sum]
  apply prod_le_prod₀ (fun i _ => sub_nonneg.mpr (probs_ok J (h.delta s hs) sp i).2)
  intro i _
  apply le_trans _ (Real.add_one_le_exp _)
  have h1 : (if i ∈ J then y j i / s else 0) ≤ probs J (δ s) s i := by
    unfold probs
    split
    · refine le_min ((div_le_one sp).mpr ?_) (div_le_div_of_nonneg_right ?_ sp.le)
      · exact (single_le_sum (f:=y j) (fun i _ => h.pos j i) (mem_univ i)).trans
          ((h.high j).trans hj.le)
      · rw [← hj];exact h.bound j i
    · rfl
  linarith

omit [Fintype V] in
lemma chance_high {e : V → ℝ} (he : ∀ i, 0 ≤ e i) (hs : 0 < s) (J B : Finset V)
    (k a : ℝ) :
    chance (probs J e s) B ≤ (if s < k*a then (1:ℝ) else 0) +
      ∑ i ∈ J, e i/s * (if i ∈ B ∧ k*a ≤ s then 1 else 0) := by
  split
  · exact le_add_of_le_of_nonneg (chance_cap (probs_ok J he hs) _)
      (sum_nonneg fun i _ => mul_nonneg (div_nonneg (he i) hs.le) (by split <;> norm_num))
  · rename_i hh
    apply (chance_sub (probs_ok J he hs) B).trans
    simp only [zero_add,probs,le_of_not_gt hh,and_true,mul_ite,mul_one,mul_zero,sum_ite_mem]
    rw [inter_comm]
    apply sum_le_sum
    exact fun _ _ => min_le_right _ _

theorem flagged (w : Scales v t) (h : LP A v t q δ y d) (hp : ∀ j, 0 ≤ p j)
    (hq : ∀ j, 0 ≤ q j) (hs : s ∈ levels t) (J : Finset V)
    (hj : ∀ i ∈ J, 4 * δ s i * small A q v k s i ≤ flow p t y s i)
    (no : tests A p q (probs J (δ s) s) ≤ 0) :
    ∑ i ∈ J, flow p t y s i ≤ 8/3*s*large q v k s := by
  have sp := w.spos hs
  let U := fun j => chance (probs J (δ s) s) (A j)
  change dot p U - dot q U ≤ 0 at no
  have lo : dot (left p t s) (fun j => 5/8 * ∑ i ∈ J, y j i / s) ≤ dot p U := by
    apply sum_le_sum
    intro j _
    by_cases ht : t j = s
    · rw [left,ite_eq_left ht]
      exact mul_le_mul_of_nonneg_left (chance_low w h hs J j ht) (hp j)
    · rw [left,ite_eq_right ht,zero_mul]
      apply mul_nonneg (hp j)
      apply sub_nonneg.mpr
      have hu := probs_ok J (h.delta s hs) sp
      simpa using (prod_le_prod₀ (s:=A j) (f:=fun i => 1 - probs J (δ s) s i) (g:=fun _ => 1)
        (fun i _ => sub_nonneg.mpr (hu i).2) (fun i _ => sub_le_self _ (hu i).1))
  have hi := dot_mono hq (fun b => chance_high (h.delta s hs) sp J (A b) k (v b))
  have el : dot (left p t s) (fun j => 5/8 * ∑ i ∈ J, y j i / s) =
      5/8 * ∑ i ∈ J, flow p t y s i / s := by
    rw [dot_scale]
    simp only [dot,flow,mul_sum,Cube.sum_div,← mul_div_assoc]
    rw [sum_comm]
  have eu : dot q (fun b => (if s < k*v b then (1:ℝ) else 0) +
      ∑ i ∈ J, δ s i/s * (if i ∈ A b ∧ k*v b ≤ s then 1 else 0)) =
      large q v k s + ∑ i ∈ J, δ s i/s * small A q v k s i := by
    simp only [dot,large,small,mul_add,sum_add_distrib,mul_sum,mul_ite,mul_one,mul_zero]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by split <;> ring
  have b := lo.trans ((sub_nonpos.mp no).trans hi)
  rw [el,eu] at b
  have c : 4 * (∑ i ∈ J, δ s i/s * small A q v k s i) ≤ ∑ i ∈ J, flow p t y s i / s := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    convert div_le_div_of_nonneg_right (hj i hi) sp.le using 1
    ring
  rw [← Cube.sum_div] at b c
  have u : (∑ i ∈ J, flow p t y s i) / s ≤ 8/3 * large q v k s := by linarith
  linarith [(div_le_iff₀ sp).mp u]
end Cube.Fit

end

/-! Geometric sums at the distinct scales and the complementary flow. -/
noncomputable section
open Finset
namespace Cube.Fit
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
  {A : I → Finset V} {v t p q : I → ℝ} {k s : ℝ}
  {δ : ℝ → V → ℝ} {y : I → V → ℝ} {d : ℝ → I → I → ℝ}

lemma spaced_sum (D : Finset ℝ) (g : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hi : ∀ a ∈ D, g a ≤ B) (pos : ∀ a ∈ D, 0 ≤ g a)
    (gap : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → 2*g a ≤ g b ∨ 2*g b ≤ g a) :
    ∑ a ∈ D, g a ≤ 2*B := by
  induction D using Finset.strongInductionOn generalizing B with
  | _ D ih =>
    by_cases e : D.Nonempty
    · obtain ⟨a,ha,hm⟩ := D.exists_max_image g e
      have l : ∑ b ∈ D.erase a, g b ≤ 2*(g a/2) := by
        apply ih _ (erase_ssubset ha) _ (div_nonneg (pos a ha) (by norm_num))
        · intro b hb
          obtain ⟨hne,hb'⟩ := mem_erase.mp hb
          rcases gap b hb' a ha hne with h|h <;> linarith [hm b hb',pos a ha]
        · exact fun b hb => pos b (mem_of_mem_erase hb)
        · exact fun b hb c hc => gap b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
      rw [← sum_erase_add D g ha]
      linarith [hi a ha]
    · rw [not_nonempty_iff_eq_empty.mp e, sum_empty];linarith

lemma large_sum (w : Scales v t) (hq : ∀ j, 0 ≤ q j) (hk : 0 < k)
    (cq : dot q v ≤ 1) : ∑ s ∈ levels t, s * large q v k s ≤ 2*k := by
  have aux (j) : (∑ s ∈ levels t, s * (if s < k*v j then q j else 0)) ≤ 2*k*(q j*v j) := by
    simp only [mul_ite,mul_zero,← sum_filter,← sum_mul]
    have B := mul_pos hk (w.vpos j)
    let D := (levels t).filter fun s => s < k * v j
    have le : ∑ s ∈ D, s ≤ 2*(k*v j) := by
      apply spaced_sum D (fun s => s) _ B.le
      · exact fun s hs => (mem_filter.mp hs).2.le
      · exact fun s hs => (w.spos (mem_filter.mp hs).1).le
      · intro a ha b hb hn
        exact hn.lt_or_gt.imp (w.space (mem_filter.mp ha).1 (mem_filter.mp hb).1)
          (w.space (mem_filter.mp hb).1 (mem_filter.mp ha).1)
    apply le_trans (mul_le_mul_of_nonneg_right le (hq j))
    exact le_of_eq (by ring)
  simp only [large,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) (fun j _ => aux j)).trans ?_
  rw [← mul_sum]
  simpa [dot] using mul_le_mul_of_nonneg_left cq (show 0 ≤ 2*k by positivity)

omit [Fintype V] in
lemma small_sum (w : Scales v t) (hq : ∀ j, 0 ≤ q j) (hk : 0 < k) (i : V) :
    ∑ s ∈ levels t, small A q v k s i / s ≤ (2/k)*price A q v i := by
  have aux (j) : (∑ s ∈ levels t, (if i ∈ A j ∧ k*v j ≤ s then q j else 0)/s) ≤
      2/k*(if i ∈ A j then q j/v j else 0) := by
    by_cases hi : i ∈ A j
    case neg => simp [hi]
    simp only [hi,true_and,ite_true,ite_div,zero_div,← sum_filter]
    have B := mul_pos hk (w.vpos j)
    let D := (levels t).filter fun s => k*v j ≤ s
    have le : ∑ s ∈ D, 1/s ≤ 2*(1/(k*v j)) := by
      apply spaced_sum D (fun s => 1/s) _ (by positivity)
      · exact fun s hs => one_div_le_one_div_of_le B (mem_filter.mp hs).2
      · exact fun s hs => div_nonneg zero_le_one (w.spos (mem_filter.mp hs).1).le
      · intro a ha b hb hn
        have ha' := (mem_filter.mp ha).1
        have hb' := (mem_filter.mp hb).1
        have a0 := w.spos ha'
        have b0 := w.spos hb'
        rcases hn.lt_or_gt with h|h
        · right; field_simp; linarith [w.space ha' hb' h]
        · left; field_simp; linarith [w.space hb' ha' h]
    have e := mul_le_mul_of_nonneg_left le (hq j)
    rw [mul_sum] at e
    simp only [← mul_div_assoc,mul_one] at e
    apply le_trans e
    exact le_of_eq (by ring)
  simp only [small,Cube.sum_div,price,mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun j _ => aux j

omit [Fintype V] in
lemma small_to_price (w : Scales v t) (hq : ∀ j, 0 ≤ q j) (i : V) :
    0 < small A q v k s i → 0 < price A q v i := by
  have pc (j : I) : 0 ≤ (if i ∈ A j then q j/v j else 0) := by
    split
    · exact div_nonneg (hq _) (w.vpos _).le
    · exact le_rfl
  intro h
  by_contra! bad
  apply h.not_ge
  apply sum_nonpos
  intro j _
  split
  · rename_i e
    have a := (single_le_sum (f:=fun j => if i ∈ A j then q j / v j else 0) (fun j _ => pc j) (mem_univ j)).trans bad
    rw [ite_eq_left e.1] at a
    simpa using (div_le_iff₀ (w.vpos j)).mp a
  · rfl

lemma complement (w : Scales v t) (h : LP A v t q δ y d)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hk : 0 < k)
    (n : (Fintype.card V:ℝ) ≤ k^3) (ok : ∀ s ∈ levels t, ThresholdsOK A p q (δ s)) :
    ∑ s ∈ levels t, ∑ i ∈ univ \ highSet A v t p q k s (δ s) y, flow p t y s i ≤ 4*k := by
  have pr (i : V) : 0 ≤ price A q v i :=
    sum_nonneg fun j _ => by split; exact div_nonneg (hq _) (w.vpos _).le;exact le_rfl
  let first := fun s i => k*(s*(flow p t y s i * δ s i * price A q v i))
  let second := fun s i => 1/k*(small A q v k s i/s/price A q v i)
  have up (s : ℝ) (hs : s ∈ levels t) : (∑ i ∈ univ \ highSet A v t p q k s (δ s) y, flow p t y s i)
      ≤ ∑ i, (first s i + second s i) := by
    have sm (i : V) : 0 ≤ small A q v k s i :=
      sum_nonneg fun j _ => by split;exact hq j;exact le_rfl
    have sp := w.spos hs
    apply le_trans (b:=∑ i ∈ univ \ highSet A v t p q k s (δ s) y, (first s i + second s i))
    · apply sum_le_sum
      intro i hi
      have ub : flow p t y s i ≤ 4 * δ s i * small A q v k s i :=
        le_of_not_gt fun gt => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,gt⟩)
      have z := young (h.flow_nn hp s i) (h.delta s hs i) (pr i) (sm i)
          (small_to_price w hq i) sp hk ub
      apply le_trans ((div_le_iff₀ sp).mp z)
      exact le_of_eq (by unfold first second; field_simp)
    · apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      have := sm i
      have := h.flow_nn hp s i
      have := h.delta s hs i
      have := pr i
      unfold first second
      positivity
  refine (sum_le_sum up).trans ?_
  simp only [sum_add_distrib]
  have e₁ : (∑ s ∈ levels t, ∑ i, first s i) ≤ k*2 := by
    simp only [first,← mul_sum]
    exact mul_le_mul_of_nonneg_left (drift_bound w h hp hq ok) hk.le
  have e₂ : (∑ s ∈ levels t, ∑ i, second s i) ≤ 2*k := by
    rw [sum_comm]
    apply le_trans (b:=∑ _ : V, 1/k*(2/k))
    · apply sum_le_sum
      intro i _
      unfold second
      rw [← mul_sum,← Cube.sum_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases (pr i).eq_or_lt with he|he
      · rw [← he,div_zero];positivity
      exact (div_le_iff₀ he).mpr (small_sum w hq hk i)
    · rw [sum_const,card_univ,nsmul_eq_mul]
      field_simp
      linarith
  linarith

theorem impossible (w : Scales v t) (h : LP A v t q δ y d)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hk : 0 < k)
    (n : (Fintype.card V:ℝ) ≤ k^3) (cp : 78*k ≤ dot p v) (cq : dot q v ≤ 1)
    (ok : ∀ s ∈ levels t, ThresholdsOK A p q (δ s))
    (coin : ∀ s ∈ levels t, tests A p q
      (probs (highSet A v t p q k s (δ s) y) (δ s) s) ≤ 0) : False := by
  let J := fun s => highSet A v t p q k s (δ s) y
  have ex : ∑ s ∈ levels t, ∑ i ∈ J s, flow p t y s i ≤ 8/3*(2*k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (large_sum w hq hk cq) (by norm_num : (0:ℝ) ≤ 8/3))
    rw [mul_sum]
    apply sum_le_sum
    intro s hs
    rw [← mul_assoc]
    exact flagged w h hp hq hs (J s) (fun i hi => (mem_filter.mp hi).2.le) (coin s hs)
  have co := complement w h hp hq hk n ok
  have tot : ∑ s ∈ levels t, ∑ i, flow p t y s i ≤ 4*k + 8/3*(2*k) := by
    refine le_trans ?_ (add_le_add co ex)
    rw [← sum_add_distrib]
    exact sum_le_sum fun s _ => (sum_sdiff (f:=flow p t y s) (subset_univ (J s))).symm.le
  linarith [flow_total h hp]

end Cube.Fit
end
end

/-! ## Oracle -/
section
/-! The two families of §6 tests operate on rational inputs. -/
open Finset
namespace Cube.Fit
variable {I V : Type} [DecidableEq V] [Fintype V] [Fintype I]
def realVec {X : Type} (p : X → ℚ) (j : X) := (p j:ℝ)

def worth (A : I → Finset V) (p q : I → ℚ) (E : Finset V) : ℚ :=
  (∑ j, if (A j ∩ E).Nonempty then p j else 0) -
  ∑ j, if (A j ∩ E).Nonempty then q j else 0

def fromScale (p t : I → ℚ) (y : I → V → ℚ) (s : ℚ) (i : V) :=
  ∑ j, (if t j = s then p j else 0) * y j i

def below (A : I → Finset V) (v q : I → ℚ) (k s : ℚ) (i : V) :=
  ∑ j, if i ∈ A j ∧ k * v j ≤ s then q j else 0

def coins (A : I → Finset V) (v t p q : I → ℚ) (k s : ℚ)
    (δ : V → ℚ) (y : I → V → ℚ) (i : V) : ℚ :=
  if 4*δ i*below A v q k s i < fromScale p t y s i then min 1 (δ i / s) else 0

def thresholdList (vs : List V) (js : List I) (A : I → Finset V) (δ : V → ℚ) :=
  js.flatMap fun b => (0 :: vs.map δ).map fun a => (A b).filter fun i => a < δ i

def candidates (vs : List V) (js : List I) (A : I → Finset V)
    (v t p q : I → ℚ) (k : ℚ) (δ : ℚ → V → ℚ) (y : I → V → ℚ) :=
  (js.map t).flatMap fun s =>
    round A p q (coins A v t p q k s (δ s) y) vs :: thresholdList vs js A (δ s)

def selectCut (A : I → Finset V) (p q : I → ℚ) : List (Finset V) → Finset V
  | [] => ∅
  | E::l => if 0 < worth A p q E then E else selectCut A p q l

def separate (vs : List V) (js : List I) (A : I → Finset V)
    (v t p q : I → ℚ) (k : ℚ) (δ : ℚ → V → ℚ) (y : I → V → ℚ) :=
  selectCut A p q (candidates vs js A v t p q k δ y) ∩ univ.biUnion A

variable {A : I → Finset V} {p q t v : I → ℚ} {δ : ℚ → V → ℚ}
  {d : ℝ → I → I → ℝ} {y : I → V → ℚ} {vs : List V} {js : List I}
  {k : ℚ} {ext : ℝ → V → ℝ}

omit [Fintype V] in
lemma worth_spec (A : I → Finset V) (p q : I → ℚ) (E : Finset V) :
    (worth A p q E : ℝ) = score A (realVec p) (realVec q) E := by
  simp [score,worth,hit,realVec,Rat.cast_sum,apply_ite Rat.cast,mul_ite]

omit [Fintype V] in
lemma selectCut_spec (l : List (Finset V)) (hn : worth A p q (selectCut A p q l) ≤ 0) :
    ∀ E ∈ l, worth A p q E ≤ 0 := by
  induction l with
  | nil => simp
  | cons E l ih =>
    by_cases he : 0 < worth A p q E
    · rw [selectCut,ite_eq_left he] at hn
      exact (he.not_ge hn).elim
    · rw [selectCut,ite_eq_right he] at hn
      exact List.forall_mem_cons.mpr ⟨le_of_not_gt he,ih hn⟩

omit [Fintype V] in
lemma clip (A : I → Finset V) (p q : I → ℚ) (E : Finset V) :
    worth A p q (E ∩ univ.biUnion A) = worth A p q E := by
  have e (j : I) : A j ∩ (E ∩ univ.biUnion A) = A j ∩ E := by
    rw [← inter_assoc,inter_eq_left.mpr]
    exact fun i hi => mem_biUnion.mpr ⟨j,mem_univ _,(mem_inter.mp hi).1⟩
  simp only [worth,e]

lemma casts (A : I → Finset V) (v t p q : I → ℚ) (k s : ℚ) (e : V → ℚ) (y : I → V → ℚ) :
    realVec (coins A v t p q k s e y) =
      probs (highSet A (realVec v) (realVec t) (realVec p) (realVec q) k s
        (realVec e) (fun j => realVec (y j))) (realVec e) s := by
  funext i
  have el : (fromScale p t y s i:ℝ) =
      flow (realVec p) (realVec t) (fun j => realVec (y j)) s i := by
    simp [flow,left,fromScale,realVec,Rat.cast_sum,apply_ite Rat.cast]
  have es : (below A v q k s i:ℝ) = small A (realVec q) (realVec v) k s i := by
    simp only [below,small,realVec,Rat.cast_sum,apply_ite Rat.cast,Rat.cast_zero]
    refine sum_congr rfl fun j _ => ?_
    simp only [← Rat.cast_mul,Rat.cast_le]
  simp only [probs,highSet,mem_filter,mem_univ,true_and,← el,← es]
  have zz : (4*(e i:ℝ)*(below A v q k s i:ℝ) < (fromScale p t y s i:ℝ)) ↔
      4*e i*below A v q k s i < fromScale p t y s i := by norm_cast
  simp only [coins,realVec,apply_ite Rat.cast,zz,Rat.cast_zero]
  split <;> norm_cast

omit [DecidableEq V] [Fintype V] [Fintype I] in
lemma threshold_mem (hv : ∀ i, i ∈ vs) (hi : ∀ j, j ∈ js) (A : I → Finset V)
    (e : V → ℚ) (b) (a : ℝ) (ha : a ∈ insert 0 ((A b).image (realVec e))) :
    cut (A b) (realVec e) a ∈ thresholdList vs js A e := by
  refine List.mem_flatMap.mpr ⟨b,hi _,List.mem_map.mpr ?_⟩
  rcases mem_insert.mp ha with rfl|ha
  · exact ⟨0,List.mem_cons_self,by simp [cut,realVec]⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ⟨e i,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hv _,rfl⟩),by simp [cut,realVec]⟩

theorem separate_spec (hv : ∀ i, i ∈ vs) (hi : ∀ j, j ∈ js)
    (e : ∀ s : ℚ, ext s = realVec (δ s))
    (w : Scales (realVec v) (realVec t))
    (h : LP A (realVec v) (realVec t) (realVec q) ext (fun j => realVec (y j)) d)
    (hp : ∀ j, 0 ≤ (p j:ℝ)) (hq : ∀ j, 0 ≤ (q j:ℝ)) (hk : (0:ℝ) < k)
    (n : (Fintype.card V:ℝ) ≤ (k:ℝ)^3)
    (cp : 78*(k:ℝ) ≤ dot (realVec p) (realVec v))
    (cq : dot (realVec q) (realVec v) ≤ 1) :
    separate vs js A v t p q k δ y ⊆ univ.biUnion A ∧
    0 < score A (realVec p) (realVec q) (separate vs js A v t p q k δ y) := by
  refine ⟨inter_subset_right,?_⟩
  rw [← worth_spec,separate,clip,Rat.cast_pos]
  by_contra! hn
  have ok := selectCut_spec _ hn
  have each (j : I) (E : Finset V) (he : E ∈
      round A p q (coins A v t p q k (t j) (δ (t j)) y) vs ::
        thresholdList vs js A (δ (t j))) : score A (realVec p) (realVec q) E ≤ 0 := by
    rw [← worth_spec,Rat.cast_nonpos]
    exact ok _ (List.mem_flatMap.mpr ⟨t j,List.mem_map.mpr ⟨j,hi j,rfl⟩,he⟩)
  refine impossible w h hp hq hk n cp cq ?_ ?_
  · intro s hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    change ThresholdsOK _ _ _ (ext (t j))
    rw [e]
    exact fun b a ha => each j _ (List.mem_cons_of_mem _ (threshold_mem hv hi A _ b a ha))
  · intro s hs
    have sp := w.spos hs
    have nn := h.delta s hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    change ∀ i, 0 ≤ ext (t j) i at nn
    rw [e] at nn
    let u := coins A v t p q k (t j) (δ (t j)) y
    have hu (i : V) : 0 ≤ u i ∧ u i ≤ 1 := by
      have c (i) : 0 ≤ realVec u i ∧ realVec u i ≤ 1 := by
        unfold u
        rw [casts]
        exact probs_ok _ nn sp i
      have hc := c i
      unfold realVec at hc
      exact_mod_cast hc
    have r := (round_ge (A:=A) (p:=p) (q:=q) hu hv).trans (each j _ List.mem_cons_self)
    change tests _ _ _ (realVec u) ≤ 0 at r
    unfold u at r
    rw [casts] at r
    change tests _ _ _ (probs (highSet _ _ _ _ _ _ _ (ext (t j)) _) (ext (t j)) _) ≤ 0
    rw [e]
    exact r

lemma candidates_count (vs : List V) (js : List I) (A : I → Finset V) (v t p q : I → ℚ)
    (k : ℚ) (δ : ℚ → V → ℚ) (y : I → V → ℚ) :
    (candidates vs js A v t p q k δ y).length =
      js.length * (js.length * (vs.length + 1) + 1) := by
  have e (a : V → ℚ) : (thresholdList vs js A a).length = js.length * (vs.length + 1) := by
    induction js with
    | nil => simp [thresholdList]
    | cons b l ih =>
      unfold thresholdList at *
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih]
      ring
  let f := fun s => round A p q (coins A v t p q k s (δ s) y) vs :: thresholdList vs js A (δ s)
  have a (l : List ℚ) : (l.flatMap f).length = l.length * (js.length * (vs.length + 1)+1) := by
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp only [List.length_cons,e]
      ring
  simpa only [List.length_map] using! a (js.map t)
end Cube.Fit
end

/-! ## RationalLP -/
section
/-! Exact rational formulation of the two finite LPs. The reference solver uses
    Fourier–Motzkin elimination. Its time is unrestricted. -/
namespace Cube.Fit.RLP
open Finset

inductive Expr (X : Type) where
  | var (i : X)
  | num (a : ℚ)
  | add (u v : Expr X)
  | mul (a : ℚ) (u : Expr X)

variable {X : Type}
open Expr

def rat (z : X → ℚ) : Expr X → ℚ
  | .var i => z i
  | .num a => a
  | .add u v => rat z u + rat z v
  | .mul a u => a * rat z u

noncomputable def ev (z : X → ℝ) : Expr X → ℝ
  | .var i => z i
  | .num a => a
  | .add u v => ev z u + ev z v
  | .mul a u => a * ev z u

def vars : Expr X → List X
  | .var i => [i]
  | .num _ => []
  | .add u v => vars u ++ vars v
  | .mul _ u => vars u

abbrev Rows (X : Type) := List (Expr X)

def Sat (P : Rows X) (z : X → ℝ) : Prop := ∀ a ∈ P, 0 ≤ ev z a
noncomputable def lift (x : X → ℚ) (i : X) : ℝ := x i

lemma cast_rat (z : X → ℚ) (a : Expr X) : (rat z a : ℝ) = ev (lift z) a := by
  induction a <;> simp_all [rat,ev,lift]

lemma agree {x y : X → ℝ} (a : Expr X) (h : ∀ i ∈ vars a, x i = y i) : ev x a = ev y a := by
  induction a with
  | var i => exact h i (by simp [vars])
  | num _ => rfl
  | add a b ha hb =>
    simp only [vars,List.mem_append] at h
    rw [ev,ev,ha (fun i hi => h i (.inl hi)),hb (fun i hi => h i (.inr hi))]
  | mul c a ha => rw [ev,ev,ha h]

def midpoint (L U : List ℚ) : ℚ :=
  if h : L ≠ [] then L.max h else if t : U ≠ [] then U.min t else 0

lemma interval {L U : List ℚ} (h : ∀ a ∈ L, ∀ b ∈ U, a ≤ b) :
    (∀ a ∈ L, a ≤ midpoint L U) ∧ (∀ b ∈ U, midpoint L U ≤ b) := by
  by_cases e : L ≠ []
  · rw [midpoint,dite_eq_left e]
    exact ⟨fun _ ha => List.le_max_of_mem ha,h _ (List.max_mem e)⟩
  push Not at e
  rw [e]
  by_cases u : U ≠ []
  · refine ⟨by simp, fun b hb => ?_⟩
    simp only [midpoint,ne_eq,not_true_eq_false,dite_eq_left u]
    exact List.min_le_of_mem hb
  push Not at u
  simp [u]

section Eliminate
variable [DecidableEq X]

def slope (i : X) : Expr X → ℚ
  | .var j => if j = i then 1 else 0
  | .num _ => 0
  | .add u v => slope i u + slope i v
  | .mul a u => a * slope i u

lemma change_one (i : X) (a : Expr X) (x : X → ℝ) (t : ℝ) :
    ev (Function.update x i t) a = ev x a + slope i a * (t - x i) := by
  induction a with
  | var j =>
    by_cases h : j = i <;> simp [ev,slope,h, Function.update_of_ne]
  | num _ => simp [ev,slope]
  | add a b ha hb => rw [ev,ev,ha,hb,slope];push_cast; ring
  | mul q a ha => rw [ev,ev,ha,slope];push_cast; ring

def combine (i : X) (a b : Expr X) := add (mul (slope i a) b) (mul (-slope i b) a)

def lower (i : X) (P : Rows X) := P.filter fun a => 0 < slope i a
def upper (i : X) (P : Rows X) := P.filter fun a => slope i a < 0
def elim (i : X) (P : Rows X) :=
  (P.filter fun a => slope i a = 0) ++
    (lower i P).flatMap fun a => (upper i P).map (combine i a)

lemma project {P : Rows X} {x : X → ℝ} (h : Sat P x) (i : X) :
    Sat (elim i P) (Function.update x i 0) := by
  intro u hu
  simp only [elim,lower,upper,List.mem_append,List.mem_filter,decide_eq_true_eq,
    List.mem_flatMap,List.mem_map] at hu
  rcases hu with ⟨hu,hs⟩|⟨a,⟨ha,hp⟩,b,⟨hb,hn⟩,rfl⟩
  · simpa [change_one,hs] using h u hu
  · have sp : (0:ℝ) < slope i a := by exact_mod_cast hp
    have sn : (slope i b:ℝ) < 0 := by exact_mod_cast hn
    simp only [combine,ev,change_one,slope,Rat.cast_add,Rat.cast_mul,Rat.cast_neg]
    linarith only [mul_nonneg sp.le (h b hb),mul_nonpos_of_nonpos_of_nonneg sn.le (h a ha)]

def stepSize (i : X) (P : Rows X) (z : X → ℚ) : ℚ :=
  midpoint ((lower i P).map fun a => -rat z a / slope i a)
    ((upper i P).map fun b => rat z b / -slope i b)

def restore (i : X) (P : Rows X) (z : X → ℚ) :=
  Function.update z i (z i + stepSize i P z)

lemma backsub {i : X} {P : Rows X} {z : X → ℚ} (h : Sat (elim i P) (lift z)) :
    Sat P (lift (restore i P z)) := by
  let L := (lower i P).map fun a => -rat z a / slope i a
  let U := (upper i P).map fun b => rat z b / -slope i b
  have comp : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
    intro l hl u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
    have hp : 0 < slope i a := of_decide_eq_true (List.mem_filter.mp ha).2
    have hn : slope i b < 0 := of_decide_eq_true (List.mem_filter.mp hb).2
    have hh := h (combine i a b) (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)))
    have hh' : 0 ≤ rat z (combine i a b) := by rw [← Rat.cast_nonneg (K:=ℝ), cast_rat];exact hh
    simp only [combine,rat] at hh'
    rw [div_le_div_iff₀ hp (neg_pos.mpr hn)]
    linarith
  have e : lift (restore i P z) =
      Function.update (lift z) i (lift z i + (stepSize i P z : ℝ)) := by
    funext j
    by_cases hj : j = i <;> simp [restore,lift,hj,Function.update_of_ne]
  intro a ha
  rw [e,change_one,add_sub_cancel_left,← cast_rat]
  have goal : 0 ≤ rat z a + slope i a * stepSize i P z := by
    rcases lt_trichotomy (slope i a) 0 with hl|hl|hl
    · have hu : stepSize i P z ≤ rat z a / -slope i a :=
        (interval comp).2 _ (List.mem_map.mpr ⟨a,List.mem_filter.mpr
          ⟨ha,decide_eq_true hl⟩,rfl⟩)
      rw [le_div_iff₀ (neg_pos.mpr hl)] at hu
      linarith
    · simp only [hl,zero_mul,add_zero]
      rw [← Rat.cast_nonneg (K:=ℝ),cast_rat]
      exact h a (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨ha,decide_eq_true hl⟩)))
    · have hd : -rat z a / slope i a ≤ stepSize i P z :=
        (interval comp).1 _ (List.mem_map.mpr ⟨a,List.mem_filter.mpr
          ⟨ha,decide_eq_true hl⟩,rfl⟩)
      rw [div_le_iff₀ hl] at hd
      linarith
  exact_mod_cast goal

def fm : List X → Rows X → X → ℚ
  | [], _ => fun _ => 0
  | i :: l, P => restore i P (fm l (elim i P))

lemma fm_sat {P : Rows X} {x : X → ℝ} {l : List X} (h : Sat P x) (s : ∀ i, i ∉ l → x i = 0) :
    Sat P (lift (fm l P)) := by
  induction l generalizing P x with
  | nil =>
    have e : lift (fm [] P) = x := by
      funext i
      simp [lift,fm,s i (by simp)]
    rw [e]
    exact h
  | cons i l ih =>
    rw [fm]
    apply backsub (ih (project h i) ?_)
    intro j hj
    by_cases e : j = i
    · simp [e]
    rw [Function.update_of_ne e]
    exact s j (by simp [e,hj])

def solve (P : Rows X) := fm (P.flatMap vars).eraseDups P

theorem solve_sat (P : Rows X) (h : ∃ x, Sat P x) : Sat P (lift (solve P)) := by
  obtain ⟨x,hx⟩ := h
  let l := (P.flatMap vars).eraseDups
  let y := fun i => if i ∈ l then x i else 0
  apply fm_sat (x:=y) (l:=l)
  · intro a ha
    rw [agree a (y:=x)]
    · exact hx a ha
    intro i hi
    have hi' : i ∈ l := by
      simp only [l,List.mem_eraseDups]
      exact List.mem_flatMap.mpr ⟨a,ha,hi⟩
    simp [y,hi']
  · exact fun i hi => ite_eq_right hi
end Eliminate

/-! Reification from lists of variables and rows. -/
variable {V I J : Type}

def sumE (l : List J) (f : J → Expr X) :=
  l.foldr (fun j a => add (f j) a) (num 0)

def leE (a b : Expr X) : Rows X := [add b (mul (-1) a)]
def allE (l : List J) (f : J → Rows X) : Rows X := l.flatMap f

@[simp] lemma leE_sat {x : X → ℝ} {a b : Expr X} :
    Sat (leE a b) x ↔ ev x a ≤ ev x b := by
  simp [leE, Sat, ev, ← sub_eq_add_neg]

@[simp] lemma allE_sat {x : X → ℝ} {l : List J} {f : J → Rows X} :
    Sat (allE l f) x ↔ ∀ j ∈ l, Sat (f j) x := by
  constructor
  · intro h j hj a ha
    exact h _ (List.mem_flatMap.mpr ⟨j,hj,ha⟩)
  · intro h a ha
    obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp ha
    exact h j hj a ha

@[simp] lemma append_sat {x : X → ℝ} {P Q : Rows X} :
    Sat (P ++ Q) x ↔ Sat P x ∧ Sat Q x := by
  simp only [Sat,List.mem_append,or_imp,forall_and]

lemma sumE_ev (x : X → ℝ) (f : J → Expr X) {l : List J} {s : Finset J}
    (nd : l.Nodup) (e : ∀ j, j ∈ l ↔ j ∈ s) :
    ev x (sumE l f) = ∑ j ∈ s, ev x (f j) := by
  classical
  have he : s = l.toFinset := by ext j; simp [e]
  rw [he,List.sum_toFinset _ nd]
  clear he e nd
  induction l with
  | nil => simp [sumE,ev]
  | cons j l ih => simp only [sumE,List.foldr_cons,ev,List.map_cons,List.sum_cons];rw [← ih];rfl

abbrev lpVars (V I : Type) := (ℚ × V) ⊕ (I × V) ⊕ (ℚ × I × I)

def deltaIndex (s : ℚ) (i : V) : lpVars V I := .inl (s,i)
def yIndex (j : I) (i : V) : lpVars V I := .inr (.inl (j,i))
def dIndex (s : ℚ) (b c : I) : lpVars V I := .inr (.inr (s,b,c))

noncomputable def realToRat (s : ℝ) := Function.invFun (fun r : ℚ => (r:ℝ)) s
@[simp] lemma realToRat_cast (q : ℚ) : realToRat (q:ℝ) = q :=
  Function.leftInverse_invFun Rat.cast_injective q

def rowSum [DecidableEq V] (vs : List V) (j : I) (B : Finset V) : Expr (lpVars V I) :=
  sumE (vs.filter fun i => i ∈ B) (fun i => var (yIndex j i))

def pairConstraints [DecidableEq V] (vs : List V) (A : I → Finset V)
    (s : ℚ) (b c : I) : Rows (lpVars V I) :=
  leE (num 0) (var (dIndex s b c)) ++
    allE (vs.filter fun i => i ∈ A b ∩ A c)
      (fun i => leE (var (deltaIndex s i)) (var (dIndex s b c)))

def rowConstraints [DecidableEq V] (vs : List V) (js : List I) (A : I → Finset V)
    (v t : I → ℚ) (j : I) : Rows (lpVars V I) :=
  allE vs (fun i =>
      leE (num 0) (var (yIndex j i)) ++
      leE (var (yIndex j i)) (var (deltaIndex (t j) i))) ++
  allE (vs.filter fun i => i ∉ A j) (fun i => leE (var (yIndex j i)) (num 0)) ++
  leE (num (v j/8)) (sumE vs fun i => var (yIndex j i)) ++
  leE (sumE vs fun i => var (yIndex j i)) (num (t j)) ++
  allE js (fun b => leE (rowSum vs j (A b)) (num (v b)))

def lpRows [DecidableEq V] (vs : List V) (js : List I) (ts : List ℚ) (A : I → Finset V)
    (v t q : I → ℚ) : Rows (lpVars V I) :=
  allE ts (fun s => allE vs (fun i => leE (num 0) (var (deltaIndex s i))) ++
    allE js (fun b => allE js (fun c => pairConstraints vs A s b c))) ++
  allE js (rowConstraints vs js A v t) ++
  leE (sumE ts fun s => mul s (sumE js fun b => mul (q b)
    (sumE js fun c => mul (q c) (var (dIndex s b c))))) (num 2)

section Encode
variable [Fintype V] [DecidableEq V] [Fintype I]
    {A : I → Finset V} {v t q : I → ℚ}
    {vs : List V} {js : List I} {ts : List ℚ}

lemma level_cast (t : I → ℚ) :
    levels (fun j => (t j:ℝ)) = (univ.image t).image (fun a : ℚ => (a:ℝ)) := by
  rw [levels,image_image];rfl

omit [Fintype V] [DecidableEq V] in
lemma sum_budget (x : lpVars V I → ℝ) (d : ℝ → I → I → ℝ)
    (hd : ∀ s : ℚ, ∀ b c, x (dIndex s b c) = d s b c)
    (nj : js.Nodup) (hj : ∀ j, j ∈ js) (nt : ts.Nodup) (ht : ∀ s, s ∈ ts ↔ s ∈ univ.image t)
    (q : I → ℚ) :
    ev x (sumE ts fun s => mul s (sumE js fun b => mul (q b)
      (sumE js fun c => mul (q c) (var (dIndex s b c))))) =
      ∑ s ∈ levels (fun j => (t j:ℝ)), s * (∑ b, (q b:ℝ) * ∑ c, (q c:ℝ) * d s b c) := by
  have hj' (j) : j ∈ js ↔ j ∈ (univ : Finset I) := by simp [hj]
  rw [sumE_ev _ _ nt ht,level_cast,sum_image (Rat.cast_injective (α:=ℝ)).injOn]
  apply sum_congr rfl
  intro s _
  rw [ev,sumE_ev _ _ nj hj']
  congr 1
  apply sum_congr rfl
  intro b _
  rw [ev,sumE_ev _ _ nj hj']
  congr 1
  apply sum_congr rfl
  intro c _
  rw [ev,ev,hd]

lemma lpRows_sat {x : lpVars V I → ℝ}
    {δ : ℝ → V → ℝ} {y : I → V → ℝ} {d : ℝ → I → I → ℝ}
    (hδ : ∀ s : ℚ, ∀ i, x (deltaIndex s i) = δ s i)
    (hy : ∀ j i, x (yIndex j i) = y j i)
    (hd : ∀ s : ℚ, ∀ b c, x (dIndex s b c) = d s b c)
    (nv : vs.Nodup) (hv : ∀ i, i ∈ vs) (nj : js.Nodup) (hj : ∀ j, j ∈ js)
    (nt : ts.Nodup) (ht : ∀ s, s ∈ ts ↔ s ∈ univ.image t) :
    Sat (lpRows vs js ts A v t q) x ↔
    LP A (fun j => (v j:ℝ)) (fun j => (t j:ℝ)) (fun j => (q j:ℝ)) δ y d := by
  have eu (j) : ev x (sumE vs fun i => var (yIndex j i)) = ∑ i, y j i := by
    rw [sumE_ev _ _ nv (show ∀ i, i ∈ vs ↔ i ∈ (univ : Finset V) by simp [hv])]
    simp only [ev,hy]
  have eb (j b) : ev x (rowSum vs j (A b)) = ∑ i ∈ A b, y j i := by
    rw [rowSum,sumE_ev _ _ (nv.filter _) (show ∀ i, i ∈ vs.filter (fun i => i ∈ A b) ↔
        i ∈ A b by simp [hv])]
    simp only [ev,hy]
  have ea {s : ℚ} (hs : s ∈ ts) : (s:ℝ) ∈ levels (fun j => (t j:ℝ)) := by
    rw [level_cast]
    exact mem_image_of_mem _ ((ht s).mp hs)
  have ex {s : ℝ} (hs : s ∈ levels (fun j => (t j:ℝ))) : ∃ a ∈ ts, (a:ℝ) = s := by
    rw [level_cast] at hs
    simpa only [ht] using mem_image.mp hs
  unfold lpRows
  simp only [append_sat, allE_sat, pairConstraints,rowConstraints,leE_sat]
  rw [sum_budget x d hd nj hj nt ht q]
  simp only [eu,eb,ev,hδ,hy,hd,Rat.cast_zero,Rat.cast_ofNat,Rat.cast_div,
    List.mem_filter,decide_eq_true_eq,hv,hj,true_and,true_implies]
  constructor
  · rintro ⟨⟨u,w⟩,g⟩
    refine ⟨?_,fun j i => ((w j).1.1.1.1 i).1,?_,fun j i => ((w j).1.1.1.1 i).2,
      fun j => (w j).1.1.2,fun j => (w j).1.2,fun j => (w j).2,?_,?_,g⟩
    · intro s hs
      obtain ⟨a,ha,rfl⟩ := ex hs
      exact (u a ha).1
    · intro j i hi
      exact le_antisymm ((w j).1.1.1.2 i hi) (((w j).1.1.1.1 i).1)
    · intro s hs b c
      obtain ⟨a,ha,rfl⟩ := ex hs
      exact ((u a ha).2 b c).1
    · intro s hs b c
      obtain ⟨a,ha,rfl⟩ := ex hs
      exact ((u a ha).2 b c).2
  · intro w
    exact ⟨⟨fun _ hs => ⟨w.delta _ (ea hs),fun b c => ⟨w.dpos _ (ea hs) b c,
      w.pair _ (ea hs) b c⟩⟩,fun j => ⟨⟨⟨⟨fun i => ⟨w.pos j i,w.bound j i⟩,
      fun i hi => (w.support j i hi).le⟩,w.low j⟩,w.high j⟩,w.rows j⟩⟩,w.budget⟩

abbrev Solver (X : Type) := Rows X → X → ℚ
def Sound (solver : Solver X) : Prop := ∀ P, (∃ x, Sat P x) → Sat P (lift (solver P))

def fitLP (solver : Solver (lpVars V I)) (vs : List V) (js : List I) (A : I → Finset V)
    (v t q : I → ℚ) := solver (lpRows vs js (js.map t).dedup A v t q)

theorem fitLP_sat {solver : Solver (lpVars V I)} (hs : Sound solver)
    (nv : vs.Nodup) (hv : ∀ i, i ∈ vs) (nj : js.Nodup) (hj : ∀ j, j ∈ js)
    (h : ∃ δ y d, LP A (fun j => (v j:ℝ)) (fun j => (t j:ℝ)) (fun j => (q j:ℝ)) δ y d) :
    let x := fitLP solver vs js A v t q
    LP A (fun j => (v j:ℝ)) (fun j => (t j:ℝ)) (fun j => (q j:ℝ))
      (fun s i => (x (deltaIndex (realToRat s) i):ℝ)) (fun j i => (x (yIndex j i):ℝ))
      (fun s b c => (x (dIndex (realToRat s) b c):ℝ)) := by
  let ts := (js.map t).dedup
  have nt : ts.Nodup := List.nodup_dedup _
  have ht : ∀ s, s ∈ ts ↔ s ∈ univ.image t := by simp [ts,hj]
  obtain ⟨δ,y,d,h⟩ := h
  let z : lpVars V I → ℝ := Sum.elim (fun u => δ u.1 u.2)
    (Sum.elim (fun u => y u.1 u.2) (fun u => d u.1 u.2.1 u.2.2))
  have sz : Sat (lpRows vs js ts A v t q) z :=
    (lpRows_sat (x:=z) (δ:=δ) (y:=y) (d:=d)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) nv hv nj hj nt ht).2 h
  let x := fitLP solver vs js A v t q
  apply (lpRows_sat (x:=lift x) (δ:=fun s i => (x (deltaIndex (realToRat s) i):ℝ))
    (y:=fun j i => (x (yIndex j i):ℝ)) (d:=fun s b c => (x (dIndex (realToRat s) b c):ℝ))
    (by simp [lift]) (fun _ _ => rfl) (by simp [lift]) nv hv nj hj nt ht).1
  exact hs _ ⟨z,sz⟩

theorem lp (h : ∃ δ y d, LP A (fun j => (v j:ℝ)) (fun j => (t j:ℝ)) (fun j => (q j:ℝ)) δ y d) :
    ∃ (δ : ℚ → V → ℚ) (y : I → V → ℚ) (d : ℚ → I → I → ℚ),
    LP A (fun j => (v j:ℝ)) (fun j => (t j:ℝ)) (fun j => (q j:ℝ))
      (fun s i => (δ (realToRat s) i:ℝ)) (fun j i => (y j i:ℝ)) (fun s b c => (d (realToRat s) b c:ℝ)) := by
  classical
  let x := fitLP solve univ.toList univ.toList A v t q
  exact ⟨fun s i => x (deltaIndex s i),fun j i => x (yIndex j i),fun s b c => x (dIndex s b c),
    fitLP_sat (solver:=solve) solve_sat univ.nodup_toList (by simp) univ.nodup_toList (by simp) h⟩

end Encode

section TracesLP
variable [DecidableEq V] {A : I → Finset V} {v : I → ℚ}
    {js : List I} {S : List (Finset V)} {K : ℚ}

def hitSum (S : List (Finset V)) (B : Finset V) : Expr (Finset V) :=
  sumE (S.filter fun E => (B ∩ E).Nonempty) var

def traceRows (js : List I) (S : List (Finset V)) (A : I → Finset V) (v : I → ℚ) (K : ℚ) :
    Rows (Finset V) :=
  allE S (fun E => leE (num 0) (var E)) ++
  allE js (fun j => leE (num (v j)) (hitSum S (A j)) ++
    leE (hitSum S (A j)) (num (K*v j)))

def fitTraces (solver : Solver (Finset V)) (js : List I) (S : List (Finset V)) (A : I → Finset V)
    (v : I → ℚ) (K : ℚ) (E : Finset V) :=
  if E ∈ S then solver (traceRows js S A v K) E else 0

variable [Fintype V]

lemma restricted {w : Finset V → ℝ} (hw : ∀ E, E ∉ S → w E = 0)
    {z : Finset V → ℝ} (hz : ∀ E ∈ S, z E = w E) (hS : S.Nodup) (B : Finset V) :
    ev z (hitSum S B) = coverage w B := by
  have he (E : Finset V) : E ∈ S.filter (fun E => (B ∩ E).Nonempty) ↔
      E ∈ S.toFinset.filter (fun E => (B ∩ E).Nonempty) := by simp
  rw [hitSum,sumE_ev _ _ (hS.filter _) he,sum_filter,coverage]
  rw [← sum_subset (f := fun E => w E * hit E B) (subset_univ S.toFinset) (fun E _ he => by
    rw [hw E (by simpa using he),zero_mul])]
  apply sum_congr rfl
  intro E he
  rw [ev,hz E (by simpa using he),hit]
  split <;> simp

theorem fitTraces_sat {solver : Solver (Finset V)} (hs : Sound solver)
    (hj : ∀ j, j ∈ js) (hS : S.Nodup)
    (h : Traces A (fun j => (v j:ℝ)) (K:ℝ) S.toFinset) :
    let w := fitTraces solver js S A v K
    (∀ E, 0 ≤ w E) ∧ (∀ E, E ∉ S → w E = 0) ∧
      ∀ i, (v i:ℝ) ≤ coverage (fun E => (w E:ℝ)) (A i) ∧
               coverage (fun E => (w E:ℝ)) (A i) ≤ (K:ℝ) * (v i:ℝ) := by
  obtain ⟨u,hu,hu',gu⟩ := h
  have he := restricted (S:=S) (w:=u) (z:=u) (by simpa using hu') (fun _ _ => rfl) hS
  have sz : Sat (traceRows js S A v K) u := by
    simp only [traceRows,append_sat,allE_sat,leE_sat,ev,Rat.cast_zero,Rat.cast_mul,he]
    exact ⟨fun E _ => hu E,fun j _ => gu j⟩
  have so := hs _ ⟨u,sz⟩
  let z := solver (traceRows js S A v K)
  let w := fitTraces solver js S A v K
  have off : ∀ E, E ∉ S → w E = 0 := fun E hn => by simp [w,fitTraces,hn]
  have eq := restricted (S:=S) (w:=lift w) (z:=lift z)
    (fun E hn => by simp [lift,off E hn])
    (fun E he => by simp [lift,w,z,fitTraces,he]) hS
  change Sat (traceRows js S A v K) (lift z) at so
  simp only [traceRows,append_sat,allE_sat,leE_sat,ev,Rat.cast_zero,Rat.cast_mul,eq] at so
  refine ⟨fun E => ?_,off,fun j => so.2 j (hj j)⟩
  by_cases he : E ∈ S
  · simpa [z,lift,fitTraces,he] using so.1 E he
  · simp [fitTraces,he]

theorem traces [Fintype I] {S : Finset (Finset V)}
    (h : Traces A (fun j => (v j:ℝ)) (K:ℝ) S) :
    ∃ w : Finset V → ℚ, (∀ E, 0 ≤ w E) ∧ (∀ E, E ∉ S → w E = 0) ∧
      ∀ i, (v i:ℝ) ≤ coverage (fun E => (w E:ℝ)) (A i) ∧
               coverage (fun E => (w E:ℝ)) (A i) ≤ (K:ℝ) * (v i:ℝ) := by
  have hs := fitTraces_sat (A:=A) (v:=v) (K:=K) (solver:=solve) (js:=univ.toList)
    solve_sat (by simp) S.nodup_toList (by simpa using h)
  exact ⟨_,hs.1,by simpa using hs.2.1,hs.2.2⟩

end TracesLP
end Cube.Fit.RLP
end

/-! ## SeparateLP -/
section
/-! The executable rational oracle of §§5–6.
Solver substitution does not change the oracle's correctness. -/
open Finset
namespace Cube.Fit
open RLP
variable {I V : Type} [DecidableEq V] [Fintype V] [Fintype I]

def sepLP (solver : Solver (lpVars V I)) (vs : List V) (js : List I) (A : I → Finset V)
    (v t : I → ℚ) (k : ℚ) (p q : I → ℚ) :=
  let z := fitLP solver vs js A v t q
  separate vs js A v t p q k
    (fun s i => z (deltaIndex s i)) (fun j i => z (yIndex j i))

variable {solver : Solver (lpVars V I)} {vs : List V} {js : List I}
    {A : I → Finset V} {v t : I → ℚ} {k : ℚ}

theorem sepLP_spec (sol : Sound solver) (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (nj : js.Nodup) (hj : ∀ j, j ∈ js) (g : Good A (realVec v))
    (w : Scales (realVec v) (realVec t)) (hk : (0:ℝ) < k)
    (n : (Fintype.card V:ℝ) ≤ (k:ℝ)^3)
    (p q : I → ℚ) (hp : ∀ j, 0 ≤ (p j:ℝ)) (hq : ∀ j, 0 ≤ (q j:ℝ))
    (cp : 78*(k:ℝ) ≤ dot (realVec p) (realVec v))
    (cq : dot (realVec q) (realVec v) ≤ 1) :
    sepLP solver vs js A v t k p q ⊆ univ.biUnion A ∧
    0 < score A (realVec p) (realVec q) (sepLP solver vs js A v t k p q) := by
  have l := fitLP_sat (A:=A) (v:=v) (t:=t) (q:=q) sol nv hv nj hj
    (feasible g w hq cq)
  let z := fitLP solver vs js A v t q
  unfold sepLP
  refine separate_spec (ext:=fun s i => (z (deltaIndex (realToRat s) i):ℝ))
    hv hj ?_ w l hp hq hk n cp cq
  intro s
  funext i
  simp [z, realVec]

theorem concrete_sep [DecidableEq I] (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (nj : js.Nodup) (hj : ∀ j, j ∈ js) (g : Good A (realVec v))
    (w : Scales (realVec v) (realVec t)) (hk : (0:ℝ) < k)
    (n : (Fintype.card V:ℝ) ≤ (k:ℝ)^3)
    (p q : I → ℚ) (hp : ∀ j, 0 ≤ (p j:ℝ)) (hq : ∀ j, 0 ≤ (q j:ℝ))
    (cp : 78*(k:ℝ) ≤ dot (realVec p) (realVec v))
    (cq : dot (realVec q) (realVec v) ≤ 1) :
    sepLP solve vs js A v t k p q ⊆ univ.biUnion A ∧
    0 < score A (realVec p) (realVec q) (sepLP solve vs js A v t k p q) :=
  sepLP_spec solve_sat nv hv nj hj g w hk n p q hp hq cp cq
end Cube.Fit
end

/-! ## Project -/
section
/-!
An alternative to the ellipsoid step of §7. For each oracle call the
positive and negative deficits give a cut request after a uniform padding.
The returned atom is scaled by the smallest label it meets. All arithmetic
in the loop is rational. The oracle is a parameter with the §6 contract.
-/
namespace Cube.Fit.Project
open Finset
variable {V I : Type} [DecidableEq V] [Fintype I]

def Separates (A : I → Finset V) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) : Prop :=
  ∀ p q : I → ℚ, (∀ j, 0 ≤ (p j:ℝ)) → (∀ j, 0 ≤ (q j:ℝ)) →
    78*(k:ℝ) ≤ dot (fun j => (p j:ℝ)) (fun j => (v j:ℝ)) →
    dot (fun j => (q j:ℝ)) (fun j => (v j:ℝ)) ≤ 1 →
    sep p q ⊆ univ.biUnion A ∧
    0 < score A (fun j => (p j:ℝ)) (fun j => (q j:ℝ)) (sep p q)

def width (m : ℕ) (k : ℚ) := 78*157*k*m
def target (k : ℚ) := 157/2*k
def total (a : I → ℚ) := ∑ j, a j
def yes (E B : Finset V) : ℚ := if (B ∩ E).Nonempty then 1 else 0
def normalize (v : I → ℚ) (D : ℚ) (a : I → ℚ) (i : I) := (a i / v i)/D
def price (A : I → Finset V) (a : I → ℚ) (E : Finset V) :=
  ∑ i, a i * yes E (A i)
def column (A : I → Finset V) (v : I → ℚ) (e : Finset V × ℚ) (i : I) :=
  e.2 / v i * yes e.1 (A i)
def labels (A : I → Finset V) (v : I → ℚ) (E : Finset V) :=
  (univ.filter fun i => (A i ∩ E).Nonempty).image v
def lightest (A : I → Finset V) (v : I → ℚ) (E : Finset V) :=
  if h : (labels A v E).Nonempty then (labels A v E).min' h else 0

def respond (A : I → Finset V) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) (a b : I → ℚ) : Finset V × ℚ :=
  if target k * total b < total a then
    let B := width (Fintype.card I) k
    let τ := total a / B
    let c := fun j => b j + τ
    let D := total c
    let E := sep (normalize v D a) (normalize v D c)
    (E, B * lightest A v E)
  else (∅,0)

variable {A : I → Finset V} {v a b : I → ℚ} {k B D : ℚ}
  {sep : (I → ℚ) → (I → ℚ) → Finset V}

lemma priced (a : I → ℚ) (E : Finset V) (A : I → Finset V) :
    (price A a E : ℝ) = ∑ i, (a i:ℝ) * hit E (A i) := by
  simp [price,yes,hit,apply_ite (fun x : ℚ => (x:ℝ))]

lemma oracle (h : Separates A v k sep) (hv : ∀ i, 0 < v i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hD : 0 < total b) (gap : 78*k*total b ≤ total a) :
    let p := normalize v (total b) a
    let q := normalize v (total b) b
    let E := sep p q
    E ⊆ univ.biUnion A ∧ price A q E < price A p E := by
  let p := normalize v (total b) a
  let q := normalize v (total b) b
  have e (w : I → ℚ) : dot (fun i => (normalize v (total b) w i : ℝ))
      (fun j => (v j:ℝ)) = ((total w / total b : ℚ):ℝ) := by
    have f : ∑ i, normalize v (total b) w i * v i = total w / total b := by
      unfold total
      rw [div_eq_mul_inv,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [normalize,div_mul_eq_mul_div,div_mul_cancel₀ _ (hv i).ne',div_eq_mul_inv]
    unfold dot
    rw [← f,Rat.cast_sum]
    simp only [Rat.cast_mul]
  have hp (i) : 0 ≤ (p i:ℝ) := by
    unfold p normalize
    exact_mod_cast div_nonneg (div_nonneg (ha i) (hv i).le) hD.le
  have hq (i) : 0 ≤ (q i:ℝ) := by
    unfold q normalize
    exact_mod_cast div_nonneg (div_nonneg (hb i) (hv i).le) hD.le
  obtain ⟨hs,hh⟩ := h p q hp hq (by
    unfold p
    rw [e]
    exact_mod_cast (le_div_iff₀ hD).mpr gap) (by
    unfold q
    rw [e,div_self hD.ne']
    simp)
  refine ⟨hs, Rat.cast_lt (K:=ℝ) |>.mp ?_⟩
  rw [priced, priced]
  exact sub_pos.mp hh

lemma identity (A : I → Finset V) (E : Finset V) (v a : I → ℚ)
    (hD : 0 < D) (w : ℚ) :
    ∑ i, a i * column A v (E,w) i = w*D * price A (normalize v D a) E := by
  rw [price, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [column, normalize]
  rw [show w * D * (a i / v i / D * yes E (A i)) =
    w * ((a i / v i / D)*D) * yes E (A i) by ring,div_mul_cancel₀ _ hD.ne']
  ring

lemma response (hv : ∀ i, 0 < v i) (hB : 0 < B) (hD : 0 < D) {E : Finset V}
    (h : price A (normalize v D b) E < price A (normalize v D a) E) :
    let w := B * lightest A v E
    let H := column A v (E,w)
    0 ≤ w ∧ (∀ i, 0 ≤ H i ∧ H i ≤ B) ∧ B ≤ ∑ i, H i ∧
      (∑ i, b i * H i) ≤ ∑ i, a i * H i := by
  have ne : (labels A v E).Nonempty := by
    by_contra hn
    have z (i : I) : yes E (A i) = 0 := by
      unfold yes
      split
      · rename_i e
        exact (hn ⟨v i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩⟩).elim
      · rfl
    simp [price,z] at h
  obtain ⟨i,hi,ei⟩ := mem_image.mp (show lightest A v E ∈ labels A v E by
    rw [lightest,dite_eq_left ne]
    exact min'_mem _ _)
  have lp : 0 < lightest A v E := ei ▸ hv i
  have wp : 0 < B * lightest A v E := mul_pos hB lp
  let H := column A v (E,B * lightest A v E)
  have bounds (j : I) : 0 ≤ H j ∧ H j ≤ B := by
    simp only [H,column,yes]
    split
    · rename_i he
      have u : lightest A v E ≤ v j := by
        rw [lightest,dite_eq_left ne]
        exact min'_le _ _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)
      rw [mul_one]
      exact ⟨(div_pos wp (hv j)).le,(div_le_iff₀ (hv j)).mpr (mul_le_mul_of_nonneg_left u hB.le)⟩
    · simp [hB.le]
  refine ⟨wp.le,bounds,?_,?_⟩
  · have e : H i = B := by
      simp only [H,column,yes,ite_eq_left (mem_filter.mp hi).2,← ei,mul_one]
      exact mul_div_cancel_right₀ B (hv i).ne'
    exact e.ge.trans (single_le_sum (f:=H) (fun j _ => (bounds j).1) (mem_univ i))
  · rw [identity _ _ _ _ hD, identity _ _ _ _ hD]
    exact mul_le_mul_of_nonneg_left h.le (mul_pos wp hD).le

variable [Nonempty I]

lemma width_large (hk : 1 ≤ k) :
    1 ≤ target k ∧ target k ≤ width (Fintype.card I) k := by
  have hi : (1:ℚ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  unfold target width
  constructor <;> nlinarith

lemma balance (hv : ∀ i, 0 < v i) (hk : 1 ≤ k)
    (sepok : Separates A v k sep) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    let e := respond A v k sep a b
    let H := column A v e
    e.1 ⊆ univ.biUnion A ∧ 0 ≤ e.2 ∧
    (∀ i, 0 ≤ H i ∧ H i ≤ width (Fintype.card I) k) ∧
    (∑ i, a i * (1-H i)) + (∑ i, b i * (H i-target k)) ≤ 0 := by
  let B := width (Fintype.card I) k
  have ht := width_large (I := I) hk
  have hp : 0 < B := lt_of_lt_of_le (by norm_num) (ht.1.trans ht.2)
  have nb : 0 ≤ total b := sum_nonneg fun i _ => hb i
  unfold respond
  split
  · rename_i g
    have ap : 0 < total a := lt_of_le_of_lt
      (mul_nonneg (by linarith [ht.1] : 0 ≤ target k) nb) g
    let τ := total a / B
    let c := fun i => b i + τ
    have tp : 0 < τ := div_pos ap hp
    have hc (i) : 0 ≤ c i := add_nonneg (hb i) tp.le
    have ec : total c = total b + Fintype.card I*τ := by
      simp [c,total,sum_add_distrib]
    have hi : (0:ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    have cp : 0 < total c := by
      rw [ec]
      exact add_pos_of_nonneg_of_pos nb (mul_pos hi tp)
    have ep : B*τ = total a := mul_div_cancel₀ _ hp.ne'
    have gap : 78*k*total c ≤ total a := by
      change 157/2*k * total b < total a at g
      rw [ec]
      unfold B width at ep
      linarith only [ep,g]
    let E := sep (normalize v (total c) a) (normalize v (total c) c)
    obtain ⟨hs,h⟩ := oracle sepok hv ha hc cp gap
    obtain ⟨hw,hH,large,pricele⟩ := response hv hp cp h
    let H := column A v (E, B * lightest A v E)
    refine ⟨hs,hw,hH,?_⟩
    change (∑ i, a i * (1-H i)) + (∑ i, b i * (H i-target k)) ≤ 0
    have ps : (∑ i, b i * H i) + τ*(∑ i, H i) ≤ ∑ i, a i * H i := by
      rw [mul_sum, ← sum_add_distrib]
      simpa only [c,add_mul] using pricele
    have ls : total a ≤ τ*(∑ i, H i) := by
      rw [← ep,mul_comm B]
      exact mul_le_mul_of_nonneg_left large tp.le
    have bn : 0 ≤ total b * target k := mul_nonneg nb (by linarith [ht.1])
    simp only [mul_sub,mul_one,sum_sub_distrib,← sum_mul]
    unfold total at ls bn
    linarith only [ls,ps,bn]
  · rename_i g
    refine ⟨empty_subset _,le_rfl,?_,?_⟩
    · intro i
      simp [column,show 0 ≤ width (Fintype.card I) k from hp.le]
    · simp only [column,zero_div,zero_mul,sub_zero,mul_one,zero_sub,mul_neg,
        sum_neg_distrib,← sum_mul]
      unfold total at g
      linarith

structure State (V I : Type) where
  a : I → ℚ
  b : I → ℚ
  atoms : List (Finset V × ℚ)

def step (A : I → Finset V) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) (s : State V I) : State V I :=
  let e := respond A v k sep s.a s.b
  let H := column A v e
  ⟨fun i => max 0 (s.a i + (1-H i)), fun i => max 0 (s.b i + (H i-target k)), e::s.atoms⟩

def run (A : I → Finset V) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) : ℕ → State V I
  | 0 => ⟨fun _ => 0,fun _ => 0,[]⟩
  | T+1 => step A v k sep (run A v k sep T)

def mass (A : I → Finset V) (v : I → ℚ) (i : I) : List (Finset V × ℚ) → ℚ
  | [] => 0
  | e::l => column A v e i + mass A v i l

def speed (m : ℕ) (k : ℚ) := 2*m*(width m k)^2

structure Inv (A : I → Finset V) (v : I → ℚ) (k : ℚ) (T : ℕ) (s : State V I) : Prop where
  len : s.atoms.length = T
  atoms : ∀ e ∈ s.atoms, e.1 ⊆ univ.biUnion A ∧ 0 ≤ e.2
  posA : ∀ i, 0 ≤ s.a i
  posB : ∀ i, 0 ≤ s.b i
  low : ∀ i, T - mass A v i s.atoms ≤ s.a i
  high : ∀ i, mass A v i s.atoms - T * target k ≤ s.b i
  norm : (∑ i, ((s.a i)^2 + (s.b i)^2)) ≤ T * speed (Fintype.card I) k

lemma clip {x z B : ℚ} (hl : -B ≤ z) (hu : z ≤ B) :
    (max 0 (x + z))^2 ≤ x^2 + B^2 + 2*(x*z) := by
  have e : (max 0 (x+z))^2 ≤ (x+z)^2 := by
    rcases le_total 0 (x+z) with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h]; simp [sq_nonneg]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

lemma run_inv (hv : ∀ i, 0 < v i) (hk : 1 ≤ k)
    (sepok : Separates A v k sep) (T : ℕ) :
    Inv A v k T (run A v k sep T) := by
  induction T with
  | zero => constructor <;> simp [run,mass]
  | succ T ih =>
    let s := run A v k sep T
    let e := respond A v k sep s.a s.b
    let H := column A v e
    let B := width (Fintype.card I) k
    obtain ⟨hs,hw,hH,inner⟩ := balance hv hk sepok ih.posA ih.posB
    rw [run]
    change Inv A v k (T+1) (step A v k sep s)
    constructor
    · change (e::s.atoms).length = T+1
      rw [List.length_cons,ih.len]
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨hs,hw⟩
      · exact ih.atoms f hf
    · exact fun i => le_max_left _ _
    · exact fun i => le_max_left _ _
    · intro i
      change ((T+1:ℕ):ℚ) - mass A v i (e::s.atoms) ≤ max 0 (s.a i + (1-H i))
      apply le_max_of_le_right
      rw [mass,Nat.cast_add,Nat.cast_one]
      have h : (T:ℚ) - mass A v i s.atoms ≤ s.a i := ih.low i
      unfold H
      linarith
    · intro i
      change mass A v i (e::s.atoms) - ((T+1:ℕ):ℚ)*target k ≤ max 0 (s.b i + (H i-target k))
      apply le_max_of_le_right
      rw [mass,Nat.cast_add,Nat.cast_one]
      have h : mass A v i s.atoms - T * target k ≤ s.b i := ih.high i
      unfold H
      linarith
    · have ht := width_large (I:=I) hk
      have per (i : I) :
          (max 0 (s.a i + (1-H i)))^2 + (max 0 (s.b i + (H i-target k)))^2 ≤
          ((s.a i)^2 + (s.b i)^2) + 2*B^2 +
            2*(s.a i*(1-H i) + s.b i*(H i-target k)) := by
        have c : 0 ≤ H i ∧ H i ≤ B := hH i
        have hb : target k ≤ B := ht.2
        have h₁ := clip (x:=s.a i) (B:=B) (z:=1-H i) (by linarith) (by linarith [ht.1])
        have h₂ := clip (x:=s.b i) (B:=B) (z:=H i-target k) (by linarith) (by linarith [ht.1])
        linarith only [h₁,h₂]
      refine (sum_le_sum fun i _ => per i).trans ?_
      rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
          ← mul_sum,Nat.cast_add,Nat.cast_one]
      have n : (∑ i, ((s.a i)^2 + (s.b i)^2)) ≤ T * speed (Fintype.card I) k := ih.norm
      change (∑ i, s.a i * (1-H i)) + (∑ i, s.b i * (H i-target k)) ≤ 0 at inner
      rw [← sum_add_distrib] at inner
      unfold speed at n ⊢
      unfold B
      linarith only [n,inner]

def calls (m : ℕ) (k : ℚ) := ⌈40000*speed m k⌉₊ + 1
def scale (T : ℕ) : ℚ := 200/(199*T)
def atoms (A : I → Finset V) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) :=
  let T := calls (Fintype.card I) k
  (run A v k sep T).atoms.map fun e => (e.1,scale T*e.2)
def compact (l : List (Finset V × ℚ)) (E : Finset V) : ℚ :=
  (l.map fun e => if e.1 = E then e.2 else 0).sum

omit [Fintype I] [Nonempty I] in
lemma compact_ok (A : I → Finset V) (v : I → ℚ) (i : I)
    (l : List (Finset V × ℚ)) (z : ℚ) [Fintype V] (hv : 0 < v i) :
    let w := compact (l.map fun e => (e.1, z*e.2))
    coverage (fun E => (w E:ℝ)) (A i) =
      ((z * mass A v i l * v i : ℚ):ℝ) := by
  induction l with
  | nil => simp [compact,coverage,mass]
  | cons e l ih =>
    let w := compact (l.map fun e => (e.1,z*e.2))
    change coverage (fun E => (w E:ℝ)) (A i) = _ at ih
    have h : (∑ E : Finset V, (if e.1 = E then ((z*e.2:ℚ):ℝ) else 0) * hit E (A i)) =
        ((z*e.2:ℚ):ℝ) * hit e.1 (A i) := by
      simp [ite_mul]
    dsimp only
    simp only [coverage,compact,List.map_cons,List.sum_cons,Rat.cast_add,
      apply_ite (fun x : ℚ => (x:ℝ)),Rat.cast_zero,add_mul,sum_add_distrib]
    rw [h]
    change _ + coverage (fun E => (w E:ℝ)) (A i) = _
    rw [ih,mass]
    have he : (yes e.1 (A i):ℝ) = hit e.1 (A i) := by
      unfold yes hit
      split <;> simp
    rw [← he, ← Rat.cast_mul, ← Rat.cast_add]
    congr 1
    unfold column
    field_simp

lemma calls_positive (m : ℕ) (k : ℚ) : 0 < calls m k := by
  unfold calls
  omega

omit [Nonempty I] in
lemma tight (hk : 1 ≤ k) {T : ℕ} {s : State V I} (h : Inv A v k T s)
    (hs : 40000*speed (Fintype.card I) k ≤ (T:ℚ)) (hp : 0 < (T:ℚ)) (i : I) :
    1 ≤ scale T * mass A v i s.atoms ∧ scale T * mass A v i s.atoms ≤ 79*k := by
  have e : (s.a i)^2 + (s.b i)^2 ≤ (T:ℚ) * speed (Fintype.card I) k :=
    (single_le_sum (f := fun j => (s.a j)^2 + (s.b j)^2)
      (fun j _ => by positivity) (mem_univ i)).trans h.norm
  have eb : s.a i ≤ (T:ℚ)/200 ∧ s.b i ≤ (T:ℚ)/200 := by
    have he : (s.a i)^2 + (s.b i)^2 ≤ ((T:ℚ)/200)^2 := by
      linarith only [e,mul_le_mul_of_nonneg_left hs hp.le]
    constructor <;> nlinarith [sq_nonneg (s.a i),sq_nonneg (s.b i)]
  have hh := h.high i
  unfold target at hh
  unfold scale
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [h.low i,mul_le_mul_of_nonneg_right hk hp.le]

theorem recover [Fintype V] (hv : ∀ i, 0 < v i) (hk : 1 ≤ k)
    (sepok : Separates A v k sep) :
    let out := atoms A v k sep
    let w := compact out
    out.length = calls (Fintype.card I) k ∧
    (∀ e ∈ out, e.1 ⊆ univ.biUnion A ∧ 0 ≤ e.2) ∧
    (∀ E, 0 ≤ w E) ∧
    (∀ i, (v i:ℝ) ≤ coverage (fun E => (w E:ℝ)) (A i) ∧
      coverage (fun E => (w E:ℝ)) (A i) ≤ 79*(k:ℝ)*v i) := by
  let T := calls (Fintype.card I) k
  let s := run A v k sep T
  have ht : 0 < (T:ℚ) := by exact_mod_cast calls_positive (Fintype.card I) k
  have inv : Inv A v k T s := run_inv hv hk sepok T
  have hs : 40000*speed (Fintype.card I) k ≤ (T:ℚ) := by
    unfold T calls
    push_cast
    exact (Nat.le_ceil _).trans (by linarith)
  have hh (e) (he : e ∈ atoms A v k sep) : e.1 ⊆ univ.biUnion A ∧ 0 ≤ e.2 := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    refine ⟨(inv.atoms f hf).1,mul_nonneg ?_ (inv.atoms f hf).2⟩
    unfold scale
    positivity
  refine ⟨?_,hh,?_,?_⟩
  · rw [atoms,List.length_map]
    exact inv.len
  · intro E
    apply List.sum_nonneg
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    split
    · exact (hh e he).2
    · exact le_rfl
  · intro i
    have hi := tight hk inv hs ht i
    have ce : coverage (fun E => (compact (atoms A v k sep) E:ℝ)) (A i) =
        ((scale T * mass A v i s.atoms * v i : ℚ):ℝ) := compact_ok A v i s.atoms (scale T) (hv i)
    rw [ce]
    have low : v i ≤ scale T * mass A v i s.atoms * v i := by
      simpa using mul_le_mul_of_nonneg_right hi.1 (hv i).le
    have up := mul_le_mul_of_nonneg_right hi.2 (hv i).le
    exact ⟨by exact_mod_cast low,by exact_mod_cast up⟩

lemma calls_bound (m : ℕ) (k : ℚ) : (calls m k:ℚ) < 40000*speed m k + 2 := by
  unfold calls
  push_cast
  have h : 0 ≤ 40000*speed m k := by unfold speed; positivity
  linarith [Nat.ceil_lt_add_one h]

end Cube.Fit.Project
end

/-! ## Scales -/
section
/-! ## Computing all dyadic scales using integer arithmetic

A common precision parameter B suffices when each positive label a/b has
a,b ≤ 2^B. First compute the integer quotient w = floor((a << B)/b).
It is positive, so its top bit gives the unique dyadic interval for a/b.
No transcendental logarithm is evaluated. -/

namespace Cube.Fit
namespace Binary

def outPair (B a b : ℕ) : ℕ × ℕ :=
  (1 <<< Nat.log2 ((a <<< B) / b), 2 <<< B)

def read (z : ℕ × ℕ) := (z.1 : ℚ) / z.2

def scale (B a b : ℕ) : ℚ := read (outPair B a b)

variable {B a b : ℕ}

lemma formula (B a b : ℕ) :
    (scale B a b : ℝ) = 2^Nat.log2 (a*2^B/b) / (2*2^B : ℝ) := by
  simp [scale,read,outPair,Nat.shiftLeft_eq]

lemma quot_pos (ha : 0 < a) (hb : 0 < b) (hd : b ≤ 2^B) : 0 < a*2^B/b := by
  apply (Nat.le_div_iff_mul_le hb).mpr
  simpa using hd.trans (Nat.le_mul_of_pos_left _ ha)

lemma interval (ha : 0 < a) (hb : 0 < b) (hd : b ≤ 2^B) :
    2*(scale B a b:ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b < 4*(scale B a b:ℝ) := by
  let w := a*2^B/b
  have hw : 0 < w := quot_pos ha hb hd
  have lo : (2:ℝ)^w.log2 * b ≤ (a:ℝ)*2^B := by
    exact_mod_cast (Nat.le_div_iff_mul_le hb).mp (Nat.log2_self_le hw.ne')
  have hi : (a:ℝ)*2^B < (2:ℝ)^(w.log2+1) * b := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_log2_self (n := w))
  rw [formula]
  rw [pow_succ] at hi
  change 2*(2^w.log2/(2*2^B:ℝ)) ≤ (a:ℝ)/b ∧ (a:ℝ)/b < 4*(2^w.log2/(2*2^B:ℝ))
  constructor <;> field_simp <;> linarith

lemma gap (B a b c d : ℕ) (h : (scale B a b:ℝ) < scale B c d) :
    2*(scale B a b:ℝ) ≤ scale B c d := by
  simp only [formula] at h ⊢
  rw [div_lt_div_iff_of_pos_right (by positivity)] at h
  have he : Nat.log2 (a*2^B/b) + 1 ≤ Nat.log2 (c*2^B/d) := by
    by_contra! hn
    exact h.not_ge (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ hn))
  rw [← mul_div_assoc, ← pow_succ']
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) (by positivity)

theorem ratio_scales {I : Type} (a b : I → ℕ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hd : ∀ i, b i ≤ 2^B) :
    Scales (fun i => (a i:ℝ) / b i) (fun i => (scale B (a i) (b i):ℝ)) :=
  ⟨fun _ => by rw [formula]; positivity,
   fun i => (interval (ha i) (hb i) (hd i)).1,
   fun i => (interval (ha i) (hb i) (hd i)).2,
   fun _ _ => gap _ _ _ _ _⟩
end Binary

def dyadic (B : ℕ) (x : ℚ) := Binary.scale B x.num.natAbs x.den
def roundedScale (N y : ℕ) := Binary.scale (N+10) y 1000

lemma positive_ratio {x : ℚ} (hp : 0 < x) : (x.num.natAbs:ℝ)/x.den = (x:ℝ) := by
  have h := Rat.num_div_den x
  rw [← Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hp.le)] at h
  have j := congrArg (fun q : ℚ => (q:ℝ)) h
  simpa using j

theorem dyadic_scales {I : Type} {B : ℕ} (x : I → ℚ) (hp : ∀ i, 0 < x i)
    (_hn : ∀ i, (x i).num.natAbs ≤ 2^B) (hd : ∀ i, (x i).den ≤ 2^B) :
    Scales (fun i => (x i:ℝ)) (fun i => (dyadic B (x i):ℝ)) := by
  have hu (i) : 0 < (x i).num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr (hp i)).ne'
  have hs := Binary.ratio_scales _ _ hu (fun i => (x i).den_pos) hd
  simp_rw [fun i => positive_ratio (hp i)] at hs
  exact hs

lemma thousand_le (N : ℕ) : 1000 ≤ 2^(N+10) :=
  le_trans (by decide : 1000 ≤ 2^10) (Nat.pow_le_pow_right (by decide) (by omega))

theorem rounded_scales {I : Type} {N : ℕ} (y : I → ℕ) (hp : ∀ i, 0 < y i)
    (_hn : ∀ i, y i ≤ 2^N) :
    Scales (fun i => (y i:ℝ)/1000) (fun i => (roundedScale N (y i):ℝ)) := by
  simpa only [Nat.cast_ofNat,roundedScale] using
    Binary.ratio_scales y (fun _ => 1000) hp (fun _ => by decide) (fun _ => thousand_le N)


namespace Binary
/-! ### Integer computation model

The five instructions below use two natural-number registers. We count one
operation per shift, integer quotient or leading-bit index. The bit-cost
model separately charges w² per instruction on w-bit words, including
the result and immediate operands. Output is an unreduced fraction, so the
model has no unit-cost normalization primitive. -/
inductive Op where
  | shift (B : ℕ)
  | quot
  | msb
  | num
  | den (B : ℕ)

def step (z : ℕ × ℕ) : Op → ℕ × ℕ
  | .shift B => (z.1 <<< B,z.2)
  | .quot => (z.1/z.2,z.2)
  | .msb => (Nat.log2 z.1,z.2)
  | .num => (1 <<< z.1,z.2)
  | .den B => (z.1,2 <<< B)

def prog (B : ℕ) : List Op := [.shift B,.quot,.msb,.num,.den B]
def bits (B : ℕ) := 2*B+2
def tariff (w : ℕ) (p : List Op) := p.length*w^2

def word (w : ℕ) (z : ℕ × ℕ) := z.1 < 2^w ∧ z.2 < 2^w
def allowed (w : ℕ) : Op → Prop
  | .shift k | .den k => k < 2^w ∧ 2 < 2^w
  | _ => 1 < 2^w

def fit (w : ℕ) (z : ℕ × ℕ) : List Op → Prop
  | [] => word w z
  | i :: is => word w z ∧ allowed w i ∧ fit w (step z i) is

lemma computation (B a b : ℕ) : (prog B).foldl step (a,b) = outPair B a b := rfl

theorem cost (B a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hn : a ≤ 2^B) (hd : b ≤ 2^B) :
    fit (bits B) (a,b) (prog B) ∧ (prog B).length = 5 ∧
      tariff (bits B) (prog B) = 5*(2*B+2)^2 ∧ read ((prog B).foldl step (a,b)) = scale B a b := by
  refine ⟨?_,rfl,rfl,rfl⟩
  have pw {k} (h : k < bits B) : 2^k < 2^bits B := Nat.pow_lt_pow_right (by decide) h
  have e : 2^B < 2^bits B := pw (by unfold bits;omega)
  have ea := hn.trans_lt e
  have eb := hd.trans_lt e
  have e2 : 2 < 2^bits B := by simpa using pw (k:=1) (by unfold bits;omega)
  have ei : B < 2^bits B := (Nat.lt_two_pow_self).trans e
  have es : a <<< B < 2^bits B := by
    rw [Nat.shiftLeft_eq]
    have h := Nat.mul_le_mul_right (2^B) hn
    rw [← pow_add] at h
    exact h.trans_lt (pw (by unfold bits;omega))
  have eq := (Nat.div_le_self (a <<< B) b).trans_lt es
  have ej := (Nat.log2_le_self _).trans_lt eq
  have ep : 0 < (a <<< B)/b := by rw [Nat.shiftLeft_eq];exact quot_pos ha hb hd
  have en : 1 <<< Nat.log2 ((a <<< B)/b) < 2^bits B := by
    rw [Nat.one_shiftLeft]
    exact (Nat.log2_self_le ep.ne').trans_lt eq
  have ed : 2 <<< B < 2^bits B := by
    rw [Nat.shiftLeft_eq, ← pow_succ']
    exact pw (by unfold bits;omega)
  have e1 : 1 < 2^bits B := by omega
  simp only [prog,fit,word,step,allowed]
  exact ⟨⟨ea,eb⟩,⟨ei,e2⟩,⟨es,eb⟩,e1,⟨eq,eb⟩,e1,⟨ej,eb⟩,e1,⟨en,eb⟩,⟨ei,e2⟩,en,ed⟩

lemma final_word {w : ℕ} {z : ℕ × ℕ} {p : List Op} (h : fit w z p) :
    word w (p.foldl step z) := by
  induction p generalizing z with
  | nil => exact h
  | cons i is ih =>
    rw [fit] at h
    exact ih h.2.2

lemma read_size {w : ℕ} {z : ℕ × ℕ} (h : word w z) (hu : 0 < z.1) (hv : 0 < z.2) :
    (read z).num.natAbs < 2^w ∧ (read z).den < 2^w := by
  rw [read,Rat.natCast_div_eq_divInt]
  have hv' : (z.2:ℤ) ≠ 0 := by exact_mod_cast hv.ne'
  have dn := Rat.num_dvd (z.1:ℤ) hv'
  have dd := Rat.den_dvd (z.1:ℤ) (z.2:ℤ)
  have hn := Int.natAbs_dvd_natAbs.mpr dn
  refine ⟨lt_of_le_of_lt (Nat.le_of_dvd hu ?_) h.1,lt_of_le_of_lt (Nat.le_of_dvd hv ?_) h.2⟩
  · simpa using hn
  · exact_mod_cast dd

lemma scale_size {a b B : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a ≤ 2^B) (hd : b ≤ 2^B) :
    (scale B a b).num.natAbs < 2^bits B ∧ (scale B a b).den < 2^bits B := by
  have width : word (bits B) (outPair B a b) := final_word (cost B a b ha hb hn hd).1
  apply read_size width
  · simp only [outPair,Nat.one_shiftLeft];positivity
  · simp only [outPair,Nat.shiftLeft_eq];positivity

end Binary
theorem dyadic_size {x : ℚ} {B : ℕ} (hp : 0 < x) (hn : x.num.natAbs ≤ 2^B)
    (hd : x.den ≤ 2^B) :
    (dyadic B x).num.natAbs < 2^(2*B+2) ∧ (dyadic B x).den < 2^(2*B+2) :=
  Binary.scale_size (Int.natAbs_pos.mpr (Rat.num_pos.mpr hp).ne') x.den_pos hn hd

theorem rounded_size {y N : ℕ} (hp : 0 < y) (hn : y ≤ 2^N) :
    (roundedScale N y).num.natAbs < 2^(2*(N+10)+2) ∧ (roundedScale N y).den < 2^(2*(N+10)+2) :=
  Binary.scale_size hp (by decide) (hn.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (thousand_le N)
end Cube.Fit


namespace Cube.Fit.Binary.FieldSearch

/-! The exact-real RAM can obtain the very same scales with arithmetic and
comparisons only. The label has already been rounded to y/1000. The counter
charges one per multiplication, division and comparison, and the loop bound
is explicit. Integer indexing is separate. -/

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def halve : ℕ → K × ℕ
  | 0 => (1,0)
  | B+1 =>
    let s : K × ℕ := halve B
    (s.1/2,s.2+1)

def doubleUp (x : K) : ℕ → K → K × ℕ
  | 0,u => (u,0)
  | k+1,u =>
    if 4*u ≤ x then
      let s := doubleUp x k (2*u)
      (s.1,s.2+3)
    else (u,2)

def run (B : ℕ) (x : K) : K × ℕ :=
  let u : K × ℕ := halve (B+1)
  let t := doubleUp x (2*B) u.1
  (t.1,t.2+u.2)

lemma halve_spec (B : ℕ) : (halve B : K × ℕ) = (1/2^B,B) := by
  induction B with
  | zero => simp [halve]
  | succ B ih => rw [halve,ih,pow_succ]; dsimp only;congr 1;ring

omit [IsStrictOrderedRing K] in
lemma doubleUp_cost (x : K) (k : ℕ) (u : K) : (doubleUp x k u).2 ≤ 3*k := by
  induction k generalizing u with
  | zero => simp [doubleUp]
  | succ k ih =>
    have h := ih (2*u)
    rw [doubleUp]
    split <;> dsimp only <;> omega

theorem arithmetic_cost (B : ℕ) (x : K) : (run B x).2 ≤ 7*B+1 := by
  unfold run
  rw [halve_spec]
  dsimp only
  have h := doubleUp_cost x (2*B) (1/2^(B+1))
  omega

lemma doubleUp_spec {x t : K} (lo : 2*t ≤ x) (hi : x < 4*t)
    (k j : ℕ) (u : K) (hk : j ≤ k) (eq : u*2^j = t) : (doubleUp x k u).1 = t := by
  induction k generalizing j u with
  | zero =>
    have hj : j = 0 := by omega
    have ha : u = t := by simpa [hj] using eq
    exact ha
  | succ k ih =>
    cases j with
    | zero =>
      simp only [pow_zero,mul_one] at eq
      rw [doubleUp,eq,ite_eq_right hi.not_ge]
    | succ j =>
      have hu : 0 < t := by linarith
      have pp : 0 < (2:K)^(j+1) := by positivity
      have up := pos_of_mul_pos_left (hu.trans_eq eq.symm) pp.le
      have ge : (2:K) ≤ 2^(j+1) := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:K) ≤ 2)
          (show 1 ≤ j+1 by omega)
      have h : 4*u ≤ x := by linarith only [lo,eq,mul_le_mul_of_nonneg_left ge up.le]
      rw [doubleUp,ite_eq_left h]
      exact ih j (2*u) (by omega) (by rw [pow_succ] at eq;linarith)

lemma arithmetic_exact {B a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : a ≤ 2^B) (hd : b ≤ 2^B) :
    (run B ((a:ℝ)/b)).1 = (scale B a b:ℝ) := by
  have h := interval ha hb hd
  let j := Nat.log2 (a*2^B/b)
  have hj : j ≤ 2*B := by
    have hs := Nat.mul_le_mul_right (2^B) hn
    rw [← pow_add,← two_mul] at hs
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.log2_self_le (quot_pos ha hb hd).ne').trans ((Nat.div_le_self ..).trans hs)
  unfold run
  rw [halve_spec]
  dsimp only
  apply doubleUp_spec h.1 h.2 _ _ _ hj
  rw [formula,pow_succ]
  unfold j
  ring

theorem rounded_exact {N y : ℕ} (hp : 0 < y) (hn : y ≤ 2^N) :
    (run (N+10) ((y:ℝ)/1000)).1 = (roundedScale N y:ℝ) ∧
      (run (N+10) ((y:ℝ)/1000)).2 ≤ 7*(N+10)+1 := by
  refine ⟨?_,arithmetic_cost _ _⟩
  have hy := hn.trans (Nat.pow_le_pow_right (by decide) (show N ≤ N+10 by omega))
  simpa only [Nat.cast_ofNat,roundedScale] using
    arithmetic_exact hp (by decide : 0 < 1000) hy (thousand_le N)

end Cube.Fit.Binary.FieldSearch
end

/-! ## Groups -/
section
/-! ## Rescaling and reassembly for exact real inputs

The group key is the smallest label in its block. Every zero-labelled row
is removed before the first positive block. Repetitions have distinct indices.
The bound m can be the exact number of positive rows or any larger bound.
-/
noncomputable section
open Finset
namespace Cube.Fit

variable {I V : Type} [Fintype I] [DecidableEq V] [Fintype V]
  {v L : I → ℝ} {y : I → ℕ} {m : ℕ} {A : I → Finset V} {f : Finset V → ℝ}
  {k z : ℝ} {w : ℝ → Finset V → ℝ}

structure Groups (v L : I → ℝ) (y : I → ℕ) (m : ℕ) : Prop where
  size : (univ.filter fun i => 0 < v i).card ≤ m
  pos : ∀ i, 0 < v i → 0 < L i
  low : ∀ i, 0 < v i → L i ≤ v i
  sep : ∀ i j, 0 < v i → 0 < v j → L j < L i → 1000 * (m:ℝ) * v j ≤ L i
  down : ∀ i, 0 < v i → 1000 * v i / L i ≤ (y i:ℝ)
  up : ∀ i, 0 < v i → (y i:ℝ) < 1000 * v i / L i + 1

def positiveRows (v : I → ℝ) := univ.filter fun i => 0 < v i
def keys (v L : I → ℝ) := (positiveRows v).image L
def block (v L : I → ℝ) (z : ℝ) := (positiveRows v).filter fun i => L i = z
def prior (v L : I → ℝ) (z : ℝ) := (positiveRows v).filter fun i => L i < z
def removed (A : I → Finset V) (v L : I → ℝ) (z : ℝ) :=
  (univ.filter fun i => v i = 0 ∨ L i < z).biUnion A
def cropped (A : I → Finset V) (v L : I → ℝ) (z : ℝ) (i : I) :=
  A i \ removed A v L z
def base (A : I → Finset V) (v L : I → ℝ) (z : ℝ) :=
  (block v L z).biUnion (cropped A v L z)
def dataRows (A : I → Finset V) (v L : I → ℝ) (z : ℝ) (i : ↥(block v L z)) :=
  cropped A v L z i.val
def dataLabels (v L : I → ℝ) (y : I → ℕ) (z : ℝ) (i : ↥(block v L z)) :=
  (y i.val:ℝ)/1000

structure BlockFits (A : I → Finset V) (v L : I → ℝ) (y : I → ℕ)
    (k : ℝ) (w : ℝ → Finset V → ℝ) : Prop where
  nn : ∀ z ∈ keys v L, ∀ E, 0 ≤ w z E
  support : ∀ z ∈ keys v L, ∀ E, w z E ≠ 0 → E ⊆ base A v L z
  approx : ∀ z ∈ keys v L, ∀ i ∈ block v L z,
    (y i:ℝ)/1000 ≤ coverage (w z) (cropped A v L z i) ∧
    coverage (w z) (cropped A v L z i) ≤ 79*k*((y i:ℝ)/1000)

def assemble (v L : I → ℝ) (w : ℝ → Finset V → ℝ) (E : Finset V) :=
  ∑ z ∈ keys v L, z * w z E

lemma mem_positiveRows {i : I} : i ∈ positiveRows v ↔ 0 < v i := by simp [positiveRows]
lemma mem_block {i : I} : i ∈ block v L z ↔ 0 < v i ∧ L i = z := by
  simp [block,mem_positiveRows]

lemma Groups.key_pos (g : Groups v L y m) (hz : z ∈ keys v L) : 0 < z := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact g.pos i (mem_positiveRows.mp hi)

lemma Groups.rounded (g : Groups v L y m) (i : I) (hi : 0 < v i) :
    v i ≤ L i * ((y i:ℝ)/1000) ∧ L i * ((y i:ℝ)/1000) ≤ v i + L i/1000 := by
  constructor
  · linarith [(div_le_iff₀ (g.pos i hi)).mp (g.down i hi)]
  · have h := (lt_div_iff₀ (g.pos i hi)).mp (sub_lt_iff_lt_add.mpr (g.up i hi))
    linarith

lemma Groups.small_past (g : Groups v L y m) (i : I) (hi : 0 < v i) :
    ∑ j ∈ prior v L (L i), v j ≤ L i / 1000 := by
  have bs : (prior v L (L i)).card ≤ m :=
    (card_le_card (filter_subset _ _)).trans g.size
  have pm : 0 < m := (card_pos.mpr ⟨i,mem_positiveRows.mpr hi⟩).trans_le g.size
  have pm' : (0:ℝ) < m := by exact_mod_cast pm
  have s : 1000 * (m:ℝ) * ∑ j ∈ prior v L (L i), v j ≤ (m:ℝ) * L i := by
    rw [mul_sum]
    apply le_trans (b := ∑ _j ∈ prior v L (L i), L i)
    · apply sum_le_sum
      intro j hj
      obtain ⟨hp,hl⟩ := mem_filter.mp hj
      exact g.sep i j hi (mem_positiveRows.mp hp) hl
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bs) (g.pos i hi).le
  apply le_of_mul_le_mul_left _ pm'
  linarith

omit [Fintype I] [Fintype V] in
lemma subadd (hf : Target f) (U W : Finset V) : f (U ∪ W) ≤ f U + f W :=
  (le_add_of_nonneg_right (hf.nn _)).trans (hf.submod U W)

omit [Fintype I] [Fintype V] in
lemma subadd_union (hf : Target f) (A : I → Finset V) (s : Finset I) :
    f (s.biUnion A) ≤ ∑ i ∈ s, f (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.empty]
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (subadd hf _ _).trans (add_le_add le_rfl ih)

omit [Fintype V] in
lemma Groups.removed_small (g : Groups v L y m) (hf : Target f) (hv : ∀ i, v i = f (A i))
    (i : I) (hi : 0 < v i) : f (removed A v L (L i)) ≤ L i / 1000 := by
  apply le_trans (subadd_union hf A _)
  apply le_trans _ (g.small_past i hi)
  unfold prior positiveRows
  rw [filter_filter, sum_filter,sum_filter]
  apply sum_le_sum
  intro j _
  have hj : 0 ≤ v j := (hv j).symm ▸ hf.nn (A j)
  rw [← hv j]
  rcases hj.eq_or_lt with e|e
  · simp [← e]
  · simp [e,e.ne']

omit [Fintype V] in
lemma Groups.cropped_lower (g : Groups v L y m) (hf : Target f) (hv : ∀ i, v i = f (A i))
    (i : I) (hi : 0 < v i) : v i - L i/1000 ≤ f (cropped A v L (L i) i) := by
  have h := subadd hf (cropped A v L (L i) i) (removed A v L (L i))
  have e : A i ⊆ cropped A v L (L i) i ∪ removed A v L (L i) := by
    rw [cropped,sdiff_union_self_eq_union]
    exact subset_union_left
  linarith [(hf.mono e).trans h,g.removed_small hf hv i hi,hv i]

omit [Fintype V] in
lemma Groups.data_bounds (g : Groups v L y m) (hf : Target f) (hv : ∀ i, v i = f (A i))
    (i : ↥(block v L z)) :
    99/100 * dataLabels v L y z i ≤ f (dataRows A v L z i) / z ∧
    f (dataRows A v L z i) / z ≤ dataLabels v L y z i := by
  obtain ⟨hi,e⟩ := mem_block.mp i.property
  have hz : 0 < z := e ▸ g.pos _ hi
  have ht := g.cropped_lower hf hv _ hi
  have hb := g.rounded _ hi
  have hl := g.low _ hi
  rw [e] at ht hb hl
  have hu : f (cropped A v L z i.val) ≤ v i.val :=
    (hf.mono sdiff_subset).trans (hv _).symm.le
  rw [le_div_iff₀ hz,div_le_iff₀ hz]
  unfold dataRows dataLabels
  constructor <;> linarith [hb.1,hb.2]

omit [Fintype V] in
theorem Groups.good (g : Groups v L y m) (hf : Target f) (hv : ∀ i, v i = f (A i))
    (hz : z ∈ keys v L) : Good (dataRows A v L z) (dataLabels v L y z) := by
  have hp := g.key_pos hz
  refine ⟨fun S => f S / z,⟨?_,?_,?_⟩,g.data_bounds hf hv⟩
  · simp [hf.empty]
  · intro S T h
    exact div_le_div_of_nonneg_right (hf.mono h) hp.le
  · intro S T
    simp only [← add_div]
    exact div_le_div_of_nonneg_right (hf.submod S T) hp.le

omit [Fintype V] in
lemma Groups.data_pos (g : Groups v L y m) (i : ↥(block v L z)) :
    0 < dataLabels v L y z i := by
  obtain ⟨hi,_⟩ := mem_block.mp i.property
  have hs := (g.rounded _ hi).1
  exact pos_of_mul_pos_right (hi.trans_le hs) (g.pos _ hi).le

omit [Fintype V] in
lemma Groups.data_nonempty (g : Groups v L y m) (hf : Target f) (hv : ∀ i, v i = f (A i))
    (i : ↥(block v L z)) : (dataRows A v L z i).Nonempty := by
  have hh := (g.data_bounds hf hv i).1
  have hl := g.data_pos i
  apply nonempty_iff_ne_empty.mpr
  intro he
  rw [he,hf.empty,zero_div] at hh
  linarith

lemma Groups.block_nonempty (hz : z ∈ keys v L) : (block v L z).Nonempty := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact ⟨i,mem_block.mpr ⟨mem_positiveRows.mp hi,rfl⟩⟩

lemma covered_sum (v L : I → ℝ) (w : ℝ → Finset V → ℝ) (T : Finset V) :
    coverage (assemble v L w) T = ∑ z ∈ keys v L, z * coverage (w z) T := by
  unfold coverage assemble
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

lemma Groups.assembled_nn (g : Groups v L y m)
    (hw : BlockFits A v L y k w) (E : Finset V) : 0 ≤ assemble v L w E :=
  sum_nonneg fun z hz => mul_nonneg (g.key_pos hz).le (hw.nn z hz E)

lemma Groups.scaled_nn (g : Groups v L y m)
    (hw : BlockFits A v L y k w) (hz : z ∈ keys v L) (T : Finset V) :
    0 ≤ z * coverage (w z) T :=
  mul_nonneg (g.key_pos hz).le (sum_nonneg fun E _ =>
    mul_nonneg (hw.nn z hz E) (by unfold hit; split <;> norm_num))

lemma BlockFits.crop_eq (hw : BlockFits A v L y k w)
    (hz : z ∈ keys v L) (i : I) :
    coverage (w z) (A i) = coverage (w z) (cropped A v L z i) := by
  apply sum_congr rfl
  intro E _
  by_cases h0 : w z E = 0
  · simp [h0]
  have hh : (A i ∩ E).Nonempty ↔ (cropped A v L z i ∩ E).Nonempty := by
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨ha,he⟩ := mem_inter.mp hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp (hw.support z hz E h0 he)
      exact ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨ha,(mem_sdiff.mp hj).2⟩,he⟩⟩
    · rintro ⟨x,hx⟩
      obtain ⟨ha,he⟩ := mem_inter.mp hx
      exact ⟨x,mem_inter.mpr ⟨(mem_sdiff.mp ha).1,he⟩⟩
  simp only [hit,hh]

lemma BlockFits.zero (hw : BlockFits A v L y k w) (hz : z ∈ keys v L)
    (i : I) (h : v i = 0 ∨ L i < z) : coverage (w z) (A i) = 0 := by
  have hs : A i ⊆ removed A v L z := fun _ hx =>
    mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,hx⟩
  rw [hw.crop_eq hz,cropped,sdiff_eq_empty_iff_subset.mpr hs]
  simp [coverage,hit]

/-- An atom meeting any set must hit a row in its own block. -/
lemma BlockFits.charge (hw : BlockFits A v L y k w)
    (hz : z ∈ keys v L) (T : Finset V) :
    coverage (w z) T ≤ ∑ i ∈ block v L z, coverage (w z) (A i) := by
  unfold coverage
  rw [sum_comm (s := block v L z)]
  apply sum_le_sum
  intro E _
  apply le_trans (b := w z E * ∑ i ∈ block v L z, hit E (A i))
  · by_cases h0 : w z E = 0
    · simp [h0]
    apply mul_le_mul_of_nonneg_left _ (hw.nn z hz E)
    have hpos (i : I) (_ : i ∈ block v L z) : 0 ≤ hit E (A i) := by
      unfold hit
      split <;> norm_num
    by_cases hh : (T ∩ E).Nonempty
    · rw [hit,ite_eq_left hh]
      obtain ⟨x,hx⟩ := hh
      have he := (mem_inter.mp hx).2
      obtain ⟨i,hi,hj⟩ := mem_biUnion.mp (hw.support z hz E h0 he)
      apply le_trans _ (single_le_sum hpos hi)
      rw [hit,ite_eq_left (show (A i ∩ E).Nonempty from
        ⟨x,mem_inter.mpr ⟨(mem_sdiff.mp hj).1,he⟩⟩)]
    · rw [hit,ite_eq_right hh]
      exact sum_nonneg hpos
  · rw [mul_sum]

def infl (k : ℝ) := 79*k*(1001/1000)
lemma Groups.own (g : Groups v L y m) (hk : 0 < k) (hw : BlockFits A v L y k w)
    (i : I) (hi : 0 < v i) :
    v i ≤ L i * coverage (w (L i)) (A i) ∧
    L i * coverage (w (L i)) (A i) ≤ infl k * v i := by
  have hz : L i ∈ keys v L := mem_image_of_mem L (mem_positiveRows.mpr hi)
  have hL := g.pos i hi
  have hr := g.rounded i hi
  have hh := hw.approx (L i) hz i (mem_block.mpr ⟨hi,rfl⟩)
  rw [hw.crop_eq hz]
  refine ⟨hr.1.trans (mul_le_mul_of_nonneg_left hh.1 hL.le),?_⟩
  apply (mul_le_mul_of_nonneg_left hh.2 hL.le).trans
  have h : L i * ((y i:ℝ)/1000) ≤ (1001/1000)*v i := by linarith [g.low i hi,hr.2]
  unfold infl
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 79*k by positivity)]

lemma Groups.other (g : Groups v L y m) (hk : 0 < k) (hw : BlockFits A v L y k w)
    (i : I) : ∑ z ∈ (keys v L).erase (L i), z * coverage (w z) (A i)
      ≤ infl k * ∑ j ∈ prior v L (L i), v j := by
  have hmap : ∀ j ∈ prior v L (L i), L j ∈ (keys v L).erase (L i) := by
    intro j hj
    obtain ⟨hp,hl⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨ne_of_lt hl,mem_image_of_mem L hp⟩
  rw [← sum_fiberwise_of_maps_to hmap v,mul_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨hne,hz'⟩ := mem_erase.mp hz
  rcases lt_or_gt_of_ne hne with he|he
  · have eq : (prior v L (L i)).filter (fun j => L j = z) = block v L z := by
      ext j
      simp only [prior,block,mem_filter]
      constructor
      · rintro ⟨⟨h,_⟩,e⟩;exact ⟨h,e⟩
      · rintro ⟨h,e⟩;exact ⟨⟨h,e.symm ▸ he⟩,e⟩
    rw [eq]
    apply (mul_le_mul_of_nonneg_left (hw.charge hz' (A i)) (g.key_pos hz').le).trans
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨hp,eqj⟩ := mem_block.mp hj
    exact eqj ▸ (g.own hk hw j hp).2
  · rw [hw.zero hz' i (Or.inr he),mul_zero]
    apply mul_nonneg (by unfold infl;positivity)
    apply sum_nonneg
    intro j hj
    exact (mem_positiveRows.mp (mem_filter.mp (mem_filter.mp hj).1).1).le

/-- The cost and accuracy conclusion for a specified family of block outputs.
    No selection is performed by this theorem. -/
theorem Groups.reassemble (g : Groups v L y m) (hf : Target f)
    (hv : ∀ i, v i = f (A i)) (hk : 0 < k) (hw : BlockFits A v L y k w) :
    (∀ E, 0 ≤ assemble v L w E) ∧ ∀ i, v i ≤ coverage (assemble v L w) (A i) ∧
      coverage (assemble v L w) (A i) ≤ 81*k*v i := by
  refine ⟨g.assembled_nn hw,fun i => ?_⟩
  rw [covered_sum]
  have hn : 0 ≤ v i := (hv i).symm ▸ hf.nn (A i)
  rcases hn.eq_or_lt with he|hi
  · have e : ∑ z ∈ keys v L, z * coverage (w z) (A i) = 0 :=
      sum_eq_zero fun z hz => by rw [hw.zero hz i (Or.inl he.symm),mul_zero]
    rw [e,← he,mul_zero]
    exact ⟨le_rfl,le_rfl⟩
  have hz : L i ∈ keys v L := mem_image_of_mem L (mem_positiveRows.mpr hi)
  obtain ⟨lo,up⟩ := g.own hk hw i hi
  constructor
  · exact lo.trans (single_le_sum (fun _ hb => g.scaled_nn hw hb (A i)) hz)
  rw [← sum_erase_add _ _ hz]
  have hsum : ∑ j ∈ prior v L (L i), v j ≤ v i / 1000 :=
    (g.small_past i hi).trans (by linarith [g.low i hi])
  have h' := (g.other hk hw i).trans
    (mul_le_mul_of_nonneg_left hsum (show 0 ≤ infl k by unfold infl; positivity))
  unfold infl at up h'
  linarith [mul_pos hk hi]

/-- Direct interface to the statistical theorem in Solution.Learning. -/
theorem Groups.fits {n : ℕ} {A : Fin n → Finset V} {v L : Fin n → ℝ} {y : Fin n → ℕ}
    (g : Groups v L y m) (hf : Target f) (hv : ∀ i, v i = f (A i)) (hk : 0 < k)
    (hw : BlockFits A v L y k w) : Stat.fits f k A (assemble v L w) := by
  obtain ⟨nn,h⟩ := g.reassemble hf hv hk hw
  exact ⟨nn,fun i => by rw [← hv i]; exact h i⟩

/-- The output of a retained family LP on the reduced rows can be used
    directly in reassembly when all retained tests lie in the reduced union. -/
theorem BlockFits.of_outputs {S : ℝ → Finset (Finset V)}
    (sub : ∀ z ∈ keys v L, ∀ E ∈ S z, E ⊆ base A v L z)
    (out : ∀ z ∈ keys v L, (∀ E, 0 ≤ w z E) ∧ (∀ E, E ∉ S z → w z E = 0) ∧
      ∀ i : ↥(block v L z),
        dataLabels v L y z i ≤ coverage (w z) (dataRows A v L z i) ∧
        coverage (w z) (dataRows A v L z i) ≤ 79*k * dataLabels v L y z i) :
    BlockFits A v L y k w := by
  refine ⟨fun z hz => (out z hz).1,?_,?_⟩
  · intro z hz E hE
    exact sub z hz E (by_contra fun h => hE ((out z hz).2.1 E h))
  · intro z hz i hi
    exact (out z hz).2.2 ⟨i,hi⟩

omit [Fintype V] in
theorem base_eq (A : I → Finset V) (v L : I → ℝ) (z : ℝ) :
    base A v L z = univ.biUnion (dataRows A v L z) := by
  ext x
  simp only [base,mem_biUnion,dataRows]
  constructor
  · rintro ⟨i,hi,hx⟩;exact ⟨⟨i,hi⟩,mem_univ _,hx⟩
  · rintro ⟨i,_,hx⟩;exact ⟨i.val,i.property,hx⟩

/-! ## Interface from deterministic sample algorithms to PMAC -/
open Cube.Stat
variable {n a : ℕ} {ε η : ℝ}

abbrev Sample (V : Type) (n : ℕ) := Fin n → Finset V × ℝ

/-- A guarantee for a specified rule of the labeled sample, independent of
    the law and target. This is an implication from empirical fitting. -/
theorem pmac_of_fit (rule : Sample V n → Finset V → ℝ)
    (hf : Target f) (hn : 0 < Fintype.card V)
    (ok : ∀ A : Fin n → Finset V, Stat.fits f (kappa V) A (rule (observations f A)))
    (μ : Law (Finset V)) (he : 0 < ε) (he' : ε < 1) (hu : 0 < η) (hu' : η < 1)
    (ha : rounds ε a) (hm : samples (Fintype.card V) ε η a ≤ n) :
    ((μ.iid n).mean fun A => bit (ε <
      μ.mass (outside f (predict (rule (observations f A)) (kappa V)) (kappa V)))) ≤ η := by
  have hk : 0 < kappa V := by
    have h : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
    exact (Real.rpow_pos_of_pos h ((1:ℝ)/3)).trans_le (Nat.le_ceil _)
  apply le_trans _ (uniform_generalization hf hn μ he he' hu hu' ha hm hk)
  exact (μ.iid n).mono fun A => bit_mono fun h => ⟨_,ok A,h⟩

/-- The grouping and the block weights are outputs of the rule.
    Only finitely many keys and atoms are used in reassembly. -/
structure Output (V : Type) (n : ℕ) where
  count : ℕ
  scale : Fin n → ℝ
  rounded : Fin n → ℕ
  weights : ℝ → Finset V → ℝ

def Output.valid (o : Output V n) (s : Sample V n) :=
  Groups (fun i => (s i).2) o.scale o.rounded o.count ∧
  BlockFits (fun i => (s i).1) (fun i => (s i).2) o.scale o.rounded (kappa V) o.weights

def Output.combine (o : Output V n) (s : Sample V n) :=
  assemble (fun i => (s i).2) o.scale o.weights

theorem Output.fit {o : Output V n} {A : Fin n → Finset V}
    (ho : o.valid (observations f A)) (hf : Target f) (hn : 0 < Fintype.card V) :
    Stat.fits f (kappa V) A (o.combine (observations f A)) := by
  have hk : 0 < kappa V := by
    have h : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
    exact (Real.rpow_pos_of_pos h ((1:ℝ)/3)).trans_le (Nat.le_ceil _)
  exact ho.1.fits hf (fun _ => rfl) hk ho.2

/-- Exact generalization guarantee for any deterministic algorithm whose
    block outputs satisfy the specified conditions on all consistent data. -/
theorem pmac_of_blocks (run : Sample V n → Output V n)
    (ok : ∀ (u : Finset V → ℝ), Target u → ∀ A : Fin n → Finset V,
      (run (observations u A)).valid (observations u A))
    (hf : Target f) (hn : 0 < Fintype.card V)
    (μ : Law (Finset V)) (he : 0 < ε) (he' : ε < 1) (hu : 0 < η) (hu' : η < 1)
    (ha : rounds ε a) (hm : samples (Fintype.card V) ε η a ≤ n) :
    ((μ.iid n).mean fun A =>
      bit (ε < μ.mass (outside f
        (predict ((run (observations f A)).combine (observations f A)) (kappa V)) (kappa V)))) ≤ η :=
  pmac_of_fit (fun s => (run s).combine s) hf hn
    (fun A => Output.fit (ok f hf A) hf hn) μ he he' hu hu' ha hm

end Cube.Fit
end
end

/-! ## Rounding -/
section
/-! ## Grouping and binary search on an indexed sample

All algorithms are polymorphic in the ordered field. They use an explicit
enumeration of the sample. Fin N uses List.finRange N. Starting at a positive
label x, each sweep moves to the least label within a factor B below x.
Each strict descent loses at least one smaller positive row. A fixed point
cannot be crossed by a sweep starting above it, so the fixed points are
exactly the minima obtained by starting a new block after a gap greater than B.
Repeated sweeps give a cubic bound independent of data magnitudes.

The operation model uses unit-cost ordered field registers with comparison,
addition, subtraction, multiplication and division. Constants 0, 1, 2 and 1000
are fixed. The number of positive rows is accumulated during the initial scan.
The binary output offset 2^k represents setting the k-th bit in the upper
child. Row indices, loop counters and the output bit string are discrete
control data. Their lengths are bounded separately from field operation cost.
-/
open Finset
namespace Cube.Fit.Round

variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Algebraic RAM accounting. The two counters count field arithmetic
and comparisons. Accesses to input rows and integer control are separate. -/
structure Run (α : Type) where
  out : α
  ops : ℕ
  cmp : ℕ

/-- Minimum of x and the labels whose B-fold is at least x. -/
def scan (v : I → K) (B x : K) : List I → Run K
  | [] => ⟨x,0,0⟩
  | j :: js =>
    let s := scan v B x js
    if x ≤ B*v j then ⟨min s.out (v j),s.ops+1,s.cmp+2⟩
    else ⟨s.out,s.ops+1,s.cmp+1⟩

variable (v : I → K) (B : K) (rows : List I)

omit [IsStrictOrderedRing K] in
theorem scan_cost (x : K) :
    (scan v B x rows).ops = rows.length ∧ (scan v B x rows).cmp ≤ 2*rows.length := by
  induction rows with
  | nil => simp [scan]
  | cons j js ih => rw [scan,List.length_cons]; split <;> dsimp only <;> omega

omit [IsStrictOrderedRing K] in
lemma scan_le (x : K) : (scan v B x rows).out ≤ x := by
  induction rows with
  | nil => exact le_rfl
  | cons j js ih =>
    rw [scan]; split
    · exact (min_le_left _ _).trans ih
    · exact ih

omit [IsStrictOrderedRing K] in
lemma scan_all (x : K) (j : I) (hj : j ∈ rows) (h : x ≤ B*v j) :
    (scan v B x rows).out ≤ v j := by
  induction rows with
  | nil => simp at hj
  | cons i is ih =>
    rw [scan]
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [ite_eq_left h];exact min_le_right _ _
    split
    · exact (min_le_left _ _).trans (ih hj)
    · exact ih hj

omit [IsStrictOrderedRing K] in
lemma scan_origin (x : K) :
    (scan v B x rows).out = x ∨
      ∃ j, (scan v B x rows).out = v j ∧ x ≤ B*v j := by
  induction rows with
  | nil => exact Or.inl rfl
  | cons j js ih =>
    rw [scan]; split
    · rename_i h
      dsimp only
      rcases le_total (scan v B x js).out (v j) with e|e
      · rw [min_eq_left e]; exact ih
      · rw [min_eq_right e]; exact Or.inr ⟨j,rfl,h⟩
    · exact ih

/-- Repeat the scan k times. Transitions are fixed by the data.
One computes B just once, outside this loop. -/
def iterate : ℕ → K → Run K
  | 0, x => ⟨x,0,0⟩
  | k+1, x =>
    let s := scan v B x rows
    let r := iterate k s.out
    ⟨r.out,s.ops+r.ops,s.cmp+r.cmp⟩

omit [IsStrictOrderedRing K] in
theorem iterate_cost (k : ℕ) (x : K) :
    (iterate v B rows k x).ops = k * rows.length ∧
      (iterate v B rows k x).cmp ≤ 2*k*rows.length := by
  induction k generalizing x with
  | zero => simp [iterate]
  | succ k ih =>
    rw [iterate]
    have h := scan_cost v B rows x
    specialize ih (scan v B x rows).out
    dsimp only
    rw [show 2*(k+1)*rows.length = 2*k*rows.length+2*rows.length by ring, Nat.succ_mul]
    omega

theorem iterate_bounds (hB : 1 ≤ B) (k : ℕ) (x : K) (hx : 0 < x) :
    0 < (iterate v B rows k x).out ∧
      (iterate v B rows k x).out ≤ x ∧ x ≤ B^k * (iterate v B rows k x).out := by
  induction k generalizing x with
  | zero => simpa [iterate] using hx
  | succ k ih =>
    have bp : 0 < B := zero_lt_one.trans_le hB
    have ge : x ≤ B * (scan v B x rows).out := by
      rcases scan_origin v B rows x with e|⟨j,e,h⟩
      · rw [e]; exact le_mul_of_one_le_left hx.le hB
      · rw [e];exact h
    have pos : 0 < (scan v B x rows).out := pos_of_mul_pos_right (hx.trans_le ge) bp.le
    obtain ⟨hl,hu,hb⟩ := ih _ pos
    rw [iterate]
    dsimp only
    refine ⟨hl,hu.trans (scan_le v B rows x),?_⟩
    rw [pow_succ',mul_assoc]
    exact ge.trans (mul_le_mul_of_nonneg_left hb bp.le)

omit [IsStrictOrderedRing K] in
lemma iterate_origin (k : ℕ) (i : I) : ∃ j, (iterate v B rows k (v i)).out = v j := by
  induction k generalizing i with
  | zero => exact ⟨i,rfl⟩
  | succ k ih =>
    rw [iterate];dsimp only
    rcases scan_origin v B rows (v i) with e|⟨j,e,_⟩
    · rw [e]; exact ih i
    · rw [e]; exact ih j

variable [Fintype I]

def below (x : K) := univ.filter fun j => 0 < v j ∧ v j < x

/-- After sufficiently many sweeps the value cannot descend further. -/
theorem stable (hB : 1 ≤ B) (x : K) (hx : 0 < x) (k : ℕ) (hk : (below v x).card ≤ k) :
    (scan v B (iterate v B rows k x).out rows).out = (iterate v B rows k x).out := by
  have drop (a : K) (ha : 0 < a) (hn : (scan v B a rows).out ≠ a) :
      (below v (scan v B a rows).out).card < (below v a).card := by
    have lt := lt_of_le_of_ne (scan_le v B rows a) hn
    obtain ⟨j,he,h⟩ := (scan_origin v B rows a).resolve_left hn
    rw [he] at lt ⊢
    have hj := pos_of_mul_pos_right (ha.trans_le h) (zero_le_one.trans hB)
    apply Finset.card_lt_card
    have sub : below v (v j) ⊆ below v a := by
      intro u hu
      obtain ⟨_,hu₁,hu₂⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_univ _,hu₁,hu₂.trans lt⟩
    exact (ssubset_iff_of_subset sub).mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj,lt⟩,by simp [below]⟩
  induction k generalizing x with
  | zero =>
    rw [iterate];dsimp only
    by_contra hn
    have h := drop x hx hn
    omega
  | succ k ih =>
    rw [iterate];dsimp only
    by_cases h : (scan v B x rows).out = x
    · rw [h]
      have eq (a : ℕ) : (iterate v B rows a x).out = x := by
        induction a with
        | zero => rfl
        | succ a ia => rw [iterate];dsimp only;rw [h,ia]
      rw [eq];exact h
    have hl := drop x hx h
    obtain ⟨_,eq,hh⟩ := (scan_origin v B rows x).resolve_left h
    have hs : 0 < (scan v B x rows).out := by
      rw [eq]
      exact pos_of_mul_pos_right (hx.trans_le hh) (zero_le_one.trans hB)
    exact ih _ hs (by omega)

omit [Fintype I] [IsStrictOrderedRing K] in
lemma barrier (all : ∀ j, j ∈ rows) (a : K) (ha : (scan v B a rows).out = a)
    (k : ℕ) (x : K) (hx : a ≤ x) : a ≤ (iterate v B rows k x).out := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [iterate];dsimp only
    apply ih
    rcases scan_origin v B rows x with e|⟨j,e,h⟩
    · rw [e]; exact hx
    · rw [e]
      exact ha.ge.trans (scan_all v B rows a j (all j) (hx.trans h))

def key (m : ℕ) (i : I) := (iterate v (1000*m) rows m (v i)).out
def count (v : I → K) := (univ.filter fun j => 0 < v j).card

omit [IsStrictOrderedRing K] in
lemma hasRow {m : ℕ} (hm : count v ≤ m) {i : I} (h : 0 < v i) : 0 < m :=
  lt_of_lt_of_le (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩) hm

lemma one_le_scale {m : ℕ} (hm : count v ≤ m) {i : I} (h : 0 < v i) :
    1 ≤ (1000:K) * m := by
  have hm' : (1:K) ≤ m := by exact_mod_cast hasRow v hm h
  linarith

lemma group_bounds {m : ℕ} (hm : count v ≤ m) (i : I) (h : 0 < v i) :
    0 < key v rows m i ∧ key v rows m i ≤ v i ∧
    v i ≤ (1000*(m:K))^m * key v rows m i :=
  iterate_bounds v _ rows (one_le_scale v hm h) _ _ h

lemma group_lower (all : ∀ j, j ∈ rows) {m : ℕ} (hm : count v ≤ m)
    (i j : I) (hi : 0 < v i) (hl : key v rows m j < key v rows m i) :
    1000 * (m:K) * v j < key v rows m i := by
  have hcard : (below v (v i)).card ≤ m := by
    refine le_trans (card_le_card ?_) hm
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1⟩
  have hs := stable v _ rows (one_le_scale v hm hi) _ hi m hcard
  by_contra! h
  have e := scan_all v _ rows (key v rows m i) j (all j) h
  have hh : key v rows m i ≤ v j := hs.ge.trans e
  exact hl.not_ge (barrier v _ rows all _ hs m (v j) hh)

/-- A group key for a positive row is itself one of the group's labels. -/
theorem key_realized (all : ∀ j, j ∈ rows) {m : ℕ} (hm : count v ≤ m)
    (i : I) (h : 0 < v i) : ∃ j, key v rows m j = key v rows m i ∧ v j = key v rows m i := by
  obtain ⟨j,e⟩ := iterate_origin v (1000*m) rows m i
  change key v rows m i = v j at e
  have hj := e ▸ (group_bounds v rows hm i h).1
  refine ⟨j,le_antisymm ((group_bounds v rows hm j hj).2.1.trans e.ge) ?_,e.symm⟩
  by_contra! hl
  have eb := group_lower v rows all hm _ _ h hl
  exact eb.not_ge (e.le.trans (le_mul_of_one_le_left (le_of_lt hj) (one_le_scale v hm h)))

/-- 2^bits exceeds the largest unrounded numerator. -/
def bits (m : ℕ) := 10 + m * (11 + m.log2)

theorem bits_polynomial (m : ℕ) : bits m ≤ 10 + m*(11+m) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left m.log2_le_self _)) _

theorem width_bound (m : ℕ) : 1000 * (1000*m)^m ≤ 2 ^ bits m := by
  have h : 1000*m ≤ 2^(11+m.log2) := by
    rw [show 11 + m.log2 = 10 + (m.log2+1) by omega, pow_add]
    have h := Nat.lt_log2_self (n := m)
    norm_num;omega
  rw [bits,pow_add,mul_comm m, pow_mul]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h _)

/-- Repeated doubling avoids a large-integer-to-field instruction. -/
def span (K : Type) [Field K] : ℕ → Run K
  | 0 => ⟨1,0,0⟩
  | k+1 =>
    let r := span K k
    ⟨r.out+r.out,r.ops+1,r.cmp⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma span_spec (k : ℕ) : (span K k).out = 2^k ∧ (span K k).ops = k ∧ (span K k).cmp = 0 := by
  induction k with
  | zero => simp [span]
  | succ k ih => simp [span,ih.1,ih.2.1,ih.2.2,pow_succ,mul_two]

/-- The output at height k is in {1,...,2^k}; the height determines
the bit position set in the upper child. No ceiling primitive is used. -/
def seek : ℕ → K → K → Run ℕ
  | 0, _, _ => ⟨1,0,0⟩
  | k+1, x, w =>
    let h := w / 2
    if x ≤ h then
      let s := seek k x h
      ⟨s.out,s.ops+1,s.cmp+1⟩
    else
      let s := seek k (x-h) h
      ⟨2^k+s.out,s.ops+2,s.cmp+1⟩

omit [IsStrictOrderedRing K] in
theorem seek_cost (k : ℕ) (x w : K) :
    (seek k x w).ops ≤ 2*k ∧ (seek k x w).cmp = k := by
  induction k generalizing x w with
  | zero => simp [seek]
  | succ k ih =>
    have h := ih x (w/2)
    have e := ih (x-w/2) (w/2)
    rw [seek]
    split <;> dsimp only <;> omega

theorem seek_spec (k : ℕ) (x : K) (hx : 0 < x) (hw : x ≤ 2^k) :
    let y := (seek k x (2^k)).out
    x ≤ (y:K) ∧ (y:K) < x + 1 ∧ y ≤ 2^k := by
  induction k generalizing x with
  | zero => simp only [seek,Nat.cast_one,pow_zero];simpa using And.intro hw hx
  | succ k ih =>
    rw [seek]
    have e : (2:K)^(k+1)/2 = 2^k := by rw [pow_succ];ring
    simp only [e]
    split
    · rename_i h
      obtain ⟨u,a,z⟩ := ih _ hx h
      exact ⟨u,a,z.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))⟩
    · rename_i h
      rw [pow_succ] at hw
      obtain ⟨u,a,z⟩ := ih (x-2^k) (by linarith) (by linarith)
      dsimp only
      push_cast
      refine ⟨by linarith,by linarith,?_⟩
      rw [pow_succ]
      omega

/-- The arithmetic route computes the rounded numerator for a positive row.
Rows of value zero need no LP. -/
def rounded (m : ℕ) (a l : K) : Run ℕ :=
  if 0 < a then
    let w := span K (bits m)
    let s := seek (bits m) (1000*a/l) w.out
    ⟨s.out,w.ops+2+s.ops,1+w.cmp+s.cmp⟩
  else ⟨0,0,1⟩

def code (m : ℕ) (i : I) := (rounded m (v i) (key v rows m i)).out

omit [IsStrictOrderedRing K] in
theorem rounded_cost (m : ℕ) (a l : K) :
    (rounded m a l).ops ≤ 3*bits m + 2 ∧ (rounded m a l).cmp ≤ bits m+1 := by
  unfold rounded
  have hw := span_spec (K:=K) (bits m)
  have hs := seek_cost (bits m) (1000*a/l) (span K (bits m)).out
  split <;> dsimp only <;> omega

theorem ceiling_spec {m : ℕ} (hm : count v ≤ m) (i : I) (h : 0 < v i) :
    1000*v i / key v rows m i ≤ (code v rows m i:K) ∧
    (code v rows m i:K) < 1000*v i / key v rows m i + 1 ∧
    code v rows m i ≤ 2^bits m := by
  obtain ⟨hp,_,hb⟩ := group_bounds v rows hm i h
  have hx : 1000*v i / key v rows m i ≤ (2:K)^bits m := by
    rw [div_le_iff₀ hp]
    have hw : 1000*(1000*(m:K))^m ≤ (2:K)^bits m := by exact_mod_cast width_bound m
    exact (mul_le_mul_of_nonneg_left hb (show (0:K) ≤ 1000 by norm_num)).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hw hp.le)
  simp only [code,rounded,ite_eq_left h,(span_spec (K:=K) (bits m)).1]
  exact seek_spec _ _ (by positivity) hx

theorem code_size {m : ℕ} (hm : count v ≤ m) (i : I) :
    (code v rows m i).log2 ≤ bits m := by
  have he : code v rows m i ≤ 2^bits m := by
    by_cases h : 0 < v i
    · exact (ceiling_spec v rows hm i h).2.2
    · simp [code,rounded,h]
  by_cases h : code v rows m i = 0
  · rw [h]; exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr
    (he.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

/-- One label's computation. This includes charging the multiplication that
forms B from the supplied length and the constant 1000. -/
def process (m : ℕ) (i : I) : Run (K × ℕ) :=
  let s := iterate v (1000*m) rows m (v i)
  let r := rounded m (v i) s.out
  ⟨(s.out,r.out),1+s.ops+r.ops,s.cmp+r.cmp⟩

omit [IsStrictOrderedRing K] [Fintype I] in
theorem process_cost (m : ℕ) (i : I) :
    (process v rows m i).out = (key v rows m i,code v rows m i) ∧
    (process v rows m i).ops ≤ m*rows.length+3*bits m+3 ∧
    (process v rows m i).cmp ≤ 2*m*rows.length+bits m+1 := by
  have h := iterate_cost v (1000*m) rows m (v i)
  have t := rounded_cost m (v i) (iterate v (1000*m) rows m (v i)).out
  unfold process
  refine ⟨rfl,?_⟩
  dsimp only
  omega

omit [IsStrictOrderedRing K] [Fintype I] in
/-- Exact-real operations for the full row list after a single length/count
scan. The input row index list is supplied, e.g. List.finRange. -/
theorem full_cost [DecidableEq I] (m : ℕ) (hm : m ≤ rows.length) :
    (∑ i ∈ rows.toFinset, ((process v rows m i).ops + (process v rows m i).cmp)) ≤
    rows.length * (7*rows.length^2 + 44*rows.length + 44) := by
  have h (i : I) : (process v rows m i).ops + (process v rows m i).cmp ≤
      7*rows.length^2 + 44*rows.length + 44 := by
    have e := (process_cost v rows m i).2
    have b := bits_polynomial m
    nlinarith [e.1,e.2,Nat.pow_le_pow_left hm 2,Nat.mul_le_mul_right rows.length hm]
  apply le_trans (sum_le_sum (s := rows.toFinset) (fun i _ => h i))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le rows)

/-- One dispatch per input row, comparing with zero and incrementing the
positive counter on success. A field counter can be incremented in parallel. -/
def tally (v : I → K) : List I → Run ℕ
  | [] => ⟨0,0,0⟩
  | i::is =>
    let s := tally v is
    if 0 < v i then ⟨s.out+1,s.ops+1,s.cmp+1⟩ else ⟨s.out,s.ops,s.cmp+1⟩

omit [IsStrictOrderedRing K] [Fintype I] in
lemma tally_spec :
    (tally v rows).out = (rows.filter fun i => decide (0 < v i)).length ∧
    (tally v rows).ops ≤ rows.length ∧ (tally v rows).cmp = rows.length := by
  induction rows with
  | nil => simp [tally]
  | cons i is ih =>
    by_cases h : 0 < v i <;> simp [tally,h,ih.1,ih.2.2] <;> omega

omit [IsStrictOrderedRing K] in
theorem tally_eq [DecidableEq I] (hn : rows.Nodup) (ha : ∀ i, i ∈ rows) :
    (tally v rows).out = count v := by
  rw [(tally_spec v rows).1,← List.toFinset_card_of_nodup (List.Nodup.filter _ hn)]
  have eq : (rows.filter fun i => decide (0 < v i)).toFinset =
      univ.filter (fun i => 0 < v i) := by
    ext i
    simp [ha i]
  rw [eq]
  rfl

omit [IsStrictOrderedRing K] [Fintype I] in
/-- End-to-end charge for all arithmetic and comparisons up to the rounded
keys and integer labels. The input length and natural loop indices form the
control part of the machine. -/
theorem all_rows {N : ℕ} (a : Fin N → K) :
    let r := List.finRange N
    let p := tally a r
    let c := fun i => process a r p.out i
    p.out = count a ∧
    p.ops + p.cmp + (∑ i, ((c i).ops + (c i).cmp)) ≤
      N * (7*N^2 + 44*N + 46) := by
  let r := List.finRange N
  have h := tally_spec a r
  have eq := tally_eq a r (List.nodup_finRange _) List.mem_finRange
  have hu : r.toFinset = univ := by ext i; simp [r]
  have hr : r.length = N := List.length_finRange
  have hp : (tally a r).out ≤ r.length := by
    rw [h.1]
    exact List.length_filter_le _ _
  have hs := full_cost a r _ hp
  rw [hu,hr] at hs
  refine ⟨eq,?_⟩
  change (tally a r).ops + (tally a r).cmp +
      (∑ i, ((process a r (tally a r).out i).ops + (process a r (tally a r).out i).cmp)) ≤ _
  linarith only [hs,h.2.1,h.2.2,hr]

end Cube.Fit.Round
end

/-! ## GroupLink -/
section
/-! ## Interface from the explicit grouping and rounding computations to §8 -/
open Finset
namespace Cube.Fit
open Round
variable {I : Type} [Fintype I]

theorem make_groups (v : I → ℝ) (rows : List I) (all : ∀ i, i ∈ rows)
    (m : ℕ) (hm : Round.count v ≤ m) :
    Groups v (Round.key v rows m) (Round.code v rows m) m where
  size := hm
  pos i h := (Round.group_bounds v rows hm i h).1
  low i h := (Round.group_bounds v rows hm i h).2.1
  sep i j hi _ h := (Round.group_lower v rows all hm i j hi h).le
  down i h := (Round.ceiling_spec v rows hm i h).1
  up i h := (Round.ceiling_spec v rows hm i h).2.1

theorem process_groups {N : ℕ} (v : Fin N → ℝ) :
    Groups v (fun i => (Round.process v (List.finRange N) (Round.count v) i).out.1)
      (fun i => (Round.process v (List.finRange N) (Round.count v) i).out.2)
      (Round.count v) :=
  make_groups v (List.finRange N) List.mem_finRange _ le_rfl

/-- Rational execution gives the real specification on the embedded labels. -/
theorem make_groups_rat (v : I → ℚ) (rows : List I) (all : ∀ i, i ∈ rows)
    (m : ℕ) (hm : Round.count v ≤ m) :
    Groups (fun i => (v i : ℝ)) (fun i => ((Round.key v rows m i : ℚ) : ℝ))
      (Round.code v rows m) m := by
  constructor
  · simpa [Round.count] using hm
  · intro i hi
    have h : 0 < v i := by exact_mod_cast hi
    exact_mod_cast (Round.group_bounds v rows hm i h).1
  · intro i hi
    have h : 0 < v i := by exact_mod_cast hi
    exact_mod_cast (Round.group_bounds v rows hm i h).2.1
  · intro i j hi _ hl
    have h : 0 < v i := by exact_mod_cast hi
    have e : Round.key v rows m j < Round.key v rows m i := by exact_mod_cast hl
    exact_mod_cast (Round.group_lower v rows all hm i j h e).le
  · intro i hi
    have h : 0 < v i := by exact_mod_cast hi
    exact_mod_cast (Round.ceiling_spec v rows hm i h).1
  · intro i hi
    have h : 0 < v i := by exact_mod_cast hi
    exact_mod_cast (Round.ceiling_spec v rows hm i h).2.1

end Cube.Fit
end

/-! ## Train -/
section
/-! From an LP algorithm on rational data to a deterministic sample-only learner.
No target value outside the observations occurs in the definitions. -/
open Finset Cube.Stat
namespace Cube.Fit.Learner
open RLP
structure Engine where
  solve : ∀ (X : Type) [DecidableEq X], Solver X

def Valid (e : Engine) := ∀ (X : Type) [DecidableEq X], Sound (e.solve X)
def elimination : Engine := ⟨fun _ _ => RLP.solve⟩
lemma elimination_valid : Valid elimination := fun _ _ => solve_sat

/-- Bounded integer search for ceil(cuberoot n). -/
def root : ℕ → ℕ
  | 0 => 0
  | n+1 => let k := root n; if n+1 ≤ k^3 then k else k+1

theorem root_spec (n : ℕ) : n ≤ root n ^ 3 ∧ (∀ a : ℕ, n ≤ a^3 → root n ≤ a) := by
  induction n with
  | zero => simp [root]
  | succ n ih =>
    rw [root]
    split
    · rename_i h
      exact ⟨h,fun a ha => ih.2 a (by omega)⟩
    · rename_i hn
      constructor
      · have hl := Nat.pow_lt_pow_left (Nat.lt_succ_self (root n)) (by decide : 3 ≠ 0)
        exact ih.1.trans_lt hl
      · intro a ha
        have e := ih.2 a (by omega)
        exact Nat.succ_le_of_lt (lt_of_le_of_ne e (by rintro rfl; contradiction))

lemma root_eq (n : ℕ) : root n = ⌈(n:ℝ)^((1:ℝ)/3)⌉₊ := by
  have h : ((n:ℝ)^((1:ℝ)/3))^3 = n := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply le_antisymm
  · apply (root_spec n).2
    have u := pow_le_pow_left₀ (by positivity) (Nat.le_ceil ((n:ℝ)^((1:ℝ)/3))) 3
    rw [h] at u
    exact_mod_cast u
  · rw [Nat.ceil_le]
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0),h]
    exact_mod_cast (root_spec n).1

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

def factor (V : Type) [Fintype V] : ℚ := root (Fintype.card V)
lemma factor_cast (V : Type) [Fintype V] : (factor V:ℝ) = kappa V := by
  simp [factor,kappa,root_eq]

omit [DecidableEq V] in
lemma factor_ok (hn : 0 < Fintype.card V) :
    1 ≤ factor V ∧ (Fintype.card V:ℝ) ≤ (factor V:ℝ)^3 := by
  have h := (root_spec (Fintype.card V)).1
  unfold factor
  have hp : 1 ≤ root (Fintype.card V) := by
    by_contra! bad
    have u : root (Fintype.card V) = 0 := by omega
    rw [u] at h
    simp at h
    omega
  exact ⟨by exact_mod_cast hp,by exact_mod_cast h⟩

def rationals (y : I → ℕ) (i : I) : ℚ := (y i:ℚ)/1000

def solveBlock [DecidableEq I] (e : Engine) (vs : List V) (js : List I)
    (A : I → Finset V) (y : I → ℕ) (N : ℕ) :=
  let t := fun j => roundedScale N (y j)
  Project.atoms A (rationals y) (factor V)
    (sepLP (e.solve _) vs js A (rationals y) t (factor V))

theorem block_spec [DecidableEq I] [Nonempty I] {e : Engine} (he : Valid e)
    {vs : List V} {js : List I} (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (nj : js.Nodup) (hj : ∀ j, j ∈ js) (hn : 0 < Fintype.card V)
    {A : I → Finset V} {y : I → ℕ} {N : ℕ}
    (g : Good A (fun i => (y i:ℝ)/1000)) (hp : ∀ i, 0 < y i)
    (hy : ∀ i, y i ≤ 2^N) :
    let out := solveBlock e vs js A y N
    let w := fun E => (Project.compact out E:ℝ)
    (∀ E, 0 ≤ w E) ∧ (∀ E, w E ≠ 0 → E ⊆ univ.biUnion A) ∧
      (∀ i, (y i:ℝ)/1000 ≤ coverage w (A i) ∧
        coverage w (A i) ≤ 79*kappa V*((y i:ℝ)/1000)) := by
  obtain ⟨hk,n⟩ := factor_ok hn
  let t := fun i => roundedScale N (y i)
  have et : realVec (rationals y) = fun i => (y i:ℝ)/1000 := by
    funext i; simp [realVec,rationals]
  have w : Scales (realVec (rationals y)) (realVec t) := by
    rw [et]; exact rounded_scales y hp hy
  let sep := sepLP (e.solve _) vs js A (rationals y) t (factor V)
  have sd : Project.Separates A (rationals y) (factor V) sep := by
    rw [← et] at g
    exact sepLP_spec (he _) nv hv nj hj g w
      (by exact_mod_cast (show 0 < factor V by linarith)) n
  have pos (i) : 0 < rationals y i := by unfold rationals;have := hp i;positivity
  obtain ⟨_,mem,nn,fit⟩ := Project.recover pos hk sd
  refine ⟨fun E => Rat.cast_nonneg.mpr (nn E),?_,?_⟩
  · intro E ne
    by_contra hn'
    apply ne
    change (Project.compact (Project.atoms A (rationals y) (factor V) sep) E : ℝ) = 0
    suffices Project.compact (Project.atoms A (rationals y) (factor V) sep) E = 0 by simp [this]
    unfold Project.compact
    apply List.sum_eq_zero
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    rw [ite_eq_right (show a.1 ≠ E by rintro rfl;exact hn' (mem a ha).1)]
  · intro i
    simpa only [factor_cast,rationals,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using! fit i


noncomputable section
variable {m : ℕ}

def ordered (X : Type) [Fintype X] [LinearOrder X] := (univ : Finset X).sort (· ≤ ·)
lemma ord_in (X : Type) [Fintype X] [LinearOrder X] (a : X) : a ∈ ordered X :=
  by simp [ordered]
lemma ord_simple (X : Type) [Fintype X] [LinearOrder X] : (ordered X).Nodup :=
  by simp [ordered]

def weights (e : Engine) (vs : List V) (A : Fin m → Finset V) (v L : Fin m → ℝ)
    (y : Fin m → ℕ) (N : ℕ) (z : ℝ) (E : Finset V) : ℝ :=
  Project.compact
    (solveBlock e vs (ordered ↥(block v L z)) (dataRows A v L z)
      (fun i => y i.val) N) E

def train (e : Engine) (vs : List V) (a : Sample V m) : Output V m :=
  let A := fun j => (a j).1
  let v := fun j => (a j).2
  let N := Round.count v
  let L := Round.key v (List.finRange m) N
  let y := Round.code v (List.finRange m) N
  ⟨N,L,y,weights e vs A v L y (Round.bits N)⟩

variable {e : Engine} {vs : List V} {f : Finset V → ℝ}
theorem valid (he : Valid e) (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (hn : 0 < Fintype.card V) (hf : Target f) (A : Fin m → Finset V) :
    (train e vs (observations f A)).valid (observations f A) := by
  let v := fun i => f (A i)
  let r := List.finRange m
  let N := Round.count v
  let L := Round.key v r N
  let y := Round.code v r N
  let W := weights e vs A v L y (Round.bits N)
  have g : Groups v L y N := make_groups v r List.mem_finRange _ le_rfl
  refine ⟨g,?_⟩
  change BlockFits A v L y (kappa V) W
  have aux (z) (hz : z ∈ keys v L) :
      (∀ E, 0 ≤ W z E) ∧ (∀ E, W z E ≠ 0 → E ⊆ base A v L z) ∧
      ∀ i : ↥(block v L z), dataLabels v L y z i ≤ coverage (W z) (dataRows A v L z i) ∧
        coverage (W z) (dataRows A v L z i) ≤ 79*kappa V*dataLabels v L y z i := by
    have : Nonempty ↥(block v L z) := by
      obtain ⟨i,hi⟩ := Groups.block_nonempty hz
      exact ⟨⟨i,hi⟩⟩
    have hy (i : ↥(block v L z)) : 0 < y i.val := by
      have h := g.data_pos i
      unfold dataLabels at h
      exact_mod_cast (show (0:ℝ) < y i.val by linarith)
    have hx (i : ↥(block v L z)) : y i.val ≤ 2^Round.bits N :=
      (Round.ceiling_spec v r (show Round.count v ≤ N from le_rfl) i.val
        (mem_block.mp i.property).1).2.2
    rw [base_eq]
    exact block_spec he nv hv (ord_simple _) (ord_in _) hn
      (A:=dataRows A v L z) (y:=fun i => y i.val)
      (g.good hf (fun _ => rfl) hz) hy hx
  exact ⟨fun z hz => (aux z hz).1,fun z hz => (aux z hz).2.1,
    fun z hz i hi => (aux z hz).2.2 ⟨i,hi⟩⟩

theorem empirical (he : Valid e) (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (hn : 0 < Fintype.card V) (hf : Target f) (A : Fin m → Finset V) :
    Stat.fits f (kappa V) A ((train e vs (observations f A)).combine (observations f A)) :=
  Output.fit (valid he nv hv hn hf A) hf hn

theorem generalizes {a : ℕ} {ε η : ℝ} (he : Valid e) (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (hn : 0 < Fintype.card V) (hf : Target f) (μ : Law (Finset V))
    (ep : 0 < ε) (e1 : ε < 1) (up : 0 < η) (u1 : η < 1)
    (ha : rounds ε a) (hm : samples (Fintype.card V) ε η a ≤ m) :
    ((μ.iid m).mean fun A => bit (ε < μ.mass (outside f
      (predict ((train e vs (observations f A)).combine (observations f A)) (kappa V))
      (kappa V)))) ≤ η :=
  pmac_of_blocks (train e vs) (fun _ h => valid he nv hv hn h) hf hn μ ep e1 up u1 ha hm

end
end Cube.Fit.Learner
end

/-! ## Result -/
section
/-! The reference implementation, with no abstract solver argument.
    The elimination routine has no polynomial bound. -/
open Finset Cube.Stat
namespace Cube.Fit.Learner
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {m a : ℕ} {ε η : ℝ}
  {f : Finset V → ℝ}

def reference (vs : List V) (s : Sample V m) := (train elimination vs s).combine s

theorem reference_fits {vs : List V} (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (hn : 0 < Fintype.card V) (hf : Target f) (A : Fin m → Finset V) :
    Stat.fits f (kappa V) A (reference vs (observations f A)) :=
  empirical elimination_valid nv hv hn hf A

theorem reference_pmac {vs : List V} (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (hn : 0 < Fintype.card V) (hf : Target f) (μ : Law (Finset V))
    (ep : 0 < ε) (e1 : ε < 1) (up : 0 < η) (u1 : η < 1)
    (ha : rounds ε a) (hm : samples (Fintype.card V) ε η a ≤ m) :
    ((μ.iid m).mean fun A => bit (ε < μ.mass (outside f
      (predict (reference vs (observations f A)) (kappa V)) (kappa V)))) ≤ η :=
  generalizes elimination_valid nv hv hn hf μ ep e1 up u1 ha hm
end
end Cube.Fit.Learner
end

/-! ## Trim -/
section
/-! Recover the exact §5 LP inequalities after a bounded additive-error solve.
    The error units at level s are εs. -/
noncomputable section
open Finset
namespace Cube.Fit
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
  {A : I → Finset V} {v t p q : I → ℝ} {k s : ℝ}
  {δ : ℝ → V → ℝ} {y : I → V → ℝ} {d : ℝ → I → I → ℝ}

structure Approx (A : I → Finset V) (v t q : I → ℝ) (ε : ℝ)
    (δ : ℝ → V → ℝ) (y : I → V → ℝ) (d : ℝ → I → I → ℝ) : Prop where
  support : ∀ j i, i ∉ A j → y j i = 0
  bound : ∀ j i, y j i ≤ δ (t j) i + ε*t j
  low : ∀ j, v j/7 - ε*t j ≤ ∑ i, y j i
  high : ∀ j, ∑ i, y j i ≤ t j + ε*t j
  rows : ∀ j b, ∑ i ∈ A b, y j i ≤ v b + ε*t j
  pos : ∀ j i, 0 ≤ y j i
  dpos : ∀ s ∈ levels t, ∀ b c, 0 ≤ d s b c
  pair : ∀ s ∈ levels t, ∀ b c, ∀ i ∈ A b ∩ A c, δ s i ≤ d s b c + ε*s
  budget : ∑ s ∈ levels t, s * (∑ b, q b * ∑ c, q c * d s b c) ≤ 2

def shrink (x a : ℝ) := max (x-a) 0

omit [Fintype V] in
lemma sum_shrink (B : Finset V) {x : V → ℝ} {a b : ℝ}
    (hx : ∀ i, 0 ≤ x i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∑ i ∈ B, x i ≤ b + a) : ∑ i ∈ B, shrink (x i) (2*a) ≤ b := by
  by_cases hn : ∃ i ∈ B, 2*a < x i
  · obtain ⟨i,hi,he⟩ := hn
    have u : ∑ j ∈ B.erase i, shrink (x j) (2*a) ≤ ∑ j ∈ B.erase i, x j := by
      apply sum_le_sum
      intro j _
      exact max_le (by linarith) (hx _)
    rw [← sum_erase_add B x hi] at h
    rw [← sum_erase_add B _ hi,shrink,max_eq_left (sub_nonneg.mpr he.le)]
    linarith
  · have eq : ∑ i ∈ B, shrink (x i) (2*a) = 0 :=
      sum_eq_zero fun i hi => max_eq_right (sub_nonpos.mpr
        (le_of_not_gt fun hz => hn ⟨i,hi,hz⟩))
    rwa [eq]

theorem repair {ε : ℝ} (sc : Scales v t) (e : Approx A v t q ε δ y d)
    (he : 0 ≤ ε) (hn : (1+2*(Fintype.card V:ℝ))*ε ≤ 1/100) :
    LP A v t q (fun s i => shrink (δ s i) (ε*s))
      (fun j i => shrink (y j i) (2*(ε*t j))) d := by
  refine ⟨fun _ _ _ => le_max_right ..,fun _ _ => le_max_right ..,?_,?_,?_,?_,?_,
    e.dpos,?_,e.budget⟩
  · intro j i hi
    rw [e.support j i hi,shrink,max_eq_right (by have := sc.pos j; linarith [mul_nonneg he this.le])]
  · intro j i
    exact max_le_max (by linarith [e.bound j i]) le_rfl
  · intro j
    have l := sum_le_sum (s:=univ) (fun i _ =>
      le_max_left (y j i - 2*(ε*t j)) (0:ℝ))
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at l
    apply le_trans _ l
    linarith only [e.low j, sc.low j, sc.pos j, mul_le_mul_of_nonneg_right hn (sc.pos j).le]
  · intro j
    exact sum_shrink _ (e.pos j) (mul_nonneg he (sc.pos j).le) (sc.pos j).le (e.high j)
  · intro j b
    exact sum_shrink _ (e.pos j) (mul_nonneg he (sc.pos j).le) (sc.vpos b).le (e.rows j b)
  · intro s hs b c i hi
    exact max_le (by linarith [e.pair s hs b c i hi]) (e.dpos s hs b c)

end Cube.Fit
end
end

/-! ## Descent -/
section
/-! Bounded rational halfspaces. A projection step with a fixed denominator.
    This algorithm aims at additive error 1/L, with L a positive integer. -/

namespace Cube.Fit.Descent
open Finset
variable {X : Type} [Fintype X]
structure Facet (X : Type) where
  a : X → ℚ
  b : ℚ

def value (r : Facet X) (x : X → ℚ) := ∑ i, r.a i * x i
noncomputable def test (r : Facet X) (z : X → ℝ) : ℝ := ∑ i, (r.a i:ℝ) * z i
noncomputable def energy (x : X → ℚ) (z : X → ℝ) := ∑ i, ((x i:ℝ)-z i)^2
def clip (s : ℚ) := min 1 (max 0 s)
def step (K : ℕ) (r : Facet X) (x : X → ℚ) (i : X) := clip (x i - r.a i/K)
def approx (R : List (Facet X)) (L : ℕ) (x : X → ℚ) :=
  ∀ r ∈ R, value r x ≤ r.b + 1/L
def select (R : List (Facet X)) (L : ℕ) (x : X → ℚ) :=
  R.find? fun r => decide (r.b + 1/L < value r x)
def run (R : List (Facet X)) (L K : ℕ) : ℕ → (X → ℚ) → (X → ℚ)
  | 0,x => x
  | n+1,x => match select R L x with
    | none => x
    | some r => run R L K n (step K r x)

lemma clipped (s : ℚ) {z : ℝ} (h : 0 ≤ z ∧ z ≤ 1) :
    ((clip s:ℝ) - z)^2 ≤ ((s:ℝ)-z)^2 := by
  unfold clip
  rcases le_or_gt s 0 with a|a
  · rw [max_eq_left a,min_eq_right (by norm_num),Rat.cast_zero]
    have u : (s:ℝ) ≤ 0 := by exact_mod_cast a
    nlinarith [h.1]
  rw [max_eq_right a.le]
  rcases le_or_gt s 1 with b|b
  · rw [min_eq_right b]
  rw [min_eq_left b.le,Rat.cast_one]
  have u : 1 ≤ (s:ℝ) := by exact_mod_cast b.le
  nlinarith [h.2]

variable {L K : ℕ} {x : X → ℚ} {z : X → ℝ}
lemma decrease {r : Facet X} (hL : 0 < L) (hK : 0 < K) (hLK : L ≤ K)
    (box : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hw : (L:ℝ)*(∑ i,(r.a i:ℝ)^2) ≤ K)
    (hz : test r z ≤ (r.b:ℝ)) (hv : r.b + 1/L < value r x) :
    energy (step K r x) z + 1/(K:ℝ)^2 < energy x z := by
  have kp : 0 < (K:ℝ) := by exact_mod_cast hK
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  have hh : (∑ i,(r.a i:ℝ)^2) ≤ (K:ℝ)/L := (le_div_iff₀ lp).mpr (by rwa [mul_comm])
  have ve : (r.b:ℝ)+1/L < (value r x:ℝ) := by
    have he : ((r.b+1/L:ℚ):ℝ) < ↑(value r x) := Rat.cast_lt.mpr hv
    push_cast at he
    exact he
  have le : energy (step K r x) z ≤ energy x z -
      2*((value r x:ℝ)-test r z)/K + (∑ i,(r.a i:ℝ)^2)/(K:ℝ)^2 := by
    unfold energy test value
    push_cast
    rw [← sum_sub_distrib,mul_sum,Cube.sum_div,Cube.sum_div,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply le_trans (clipped _ (box i))
    push_cast
    exact le_of_eq (by ring)
  have gain : (K:ℝ)/L < (K:ℝ)*((value r x:ℝ)-test r z) := by
    rw [div_eq_mul_one_div (K:ℝ)]
    exact mul_lt_mul_of_pos_left (by linarith) kp
  have bonus : 1 ≤ (K:ℝ)/L := (one_le_div lp).mpr (by exact_mod_cast hLK)
  apply lt_of_le_of_lt (add_le_add_left le _)
  field_simp
  linarith

def limit (X : Type) [Fintype X] (K : ℕ) := Fintype.card X * K^2+1

theorem run_sound (R : List (Facet X)) (hL : 0 < L) (hK : L ≤ K)
    (box : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hw : ∀ r ∈ R, (L:ℝ)*(∑ i,(r.a i:ℝ)^2) ≤ K)
    (hz : ∀ r ∈ R, test r z ≤ (r.b:ℝ)) (N : ℕ) (x : X → ℚ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hn : energy x z < (N:ℝ)/(K:ℝ)^2) :
    (∀ i, 0 ≤ run R L K N x i ∧ run R L K N x i ≤ 1) ∧ approx R L (run R L K N x) := by
  induction N generalizing x with
  | zero =>
    have nn : 0 ≤ energy x z := sum_nonneg fun i _ => sq_nonneg _
    simp only [Nat.cast_zero,zero_div] at hn
    exact (hn.not_ge nn).elim
  | succ N ih =>
    rw [run]
    cases he : select R L x with
    | none =>
      refine ⟨hx,fun r hr => ?_⟩
      unfold select at he
      have h := List.find?_eq_none.mp he r hr
      simpa using h
    | some r =>
      have hr := List.mem_of_find?_eq_some he
      unfold select at he
      have ht := List.find?_some he
      have bad : r.b+1/L < value r x := by simpa using ht
      have h := decrease hL (hL.trans_le hK) hK box (hw r hr) (hz r hr) bad
      refine ih _ (fun i => ?_) ?_
      · exact ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
      · rw [Nat.cast_succ,add_div] at hn
        linarith

theorem find_point (R : List (Facet X)) (hL : 0 < L) (hK : L ≤ K)
    (box : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hw : ∀ r ∈ R, (L:ℝ)*(∑ i,(r.a i:ℝ)^2) ≤ K)
    (hz : ∀ r ∈ R, test r z ≤ (r.b:ℝ)) :
    let x := run R L K (limit X K) (fun _ => 0)
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ approx R L x := by
  refine run_sound R hL hK box hw hz _ _ (by simp) ?_
  have le : energy (fun _ : X => 0) z ≤ (Fintype.card X:ℝ) := by
    have u (i : X) : (↑(0:ℚ)-z i)^2 ≤ (1:ℝ) := by
      rw [Rat.cast_zero];nlinarith [(box i).1,(box i).2]
    simpa [energy] using sum_le_sum (s:=univ) (fun i _ => u i)
  have kp : 0 < (K:ℝ) := by exact_mod_cast hL.trans_le hK
  apply lt_of_le_of_lt le
  rw [lt_div_iff₀ (by positivity),limit]
  push_cast
  linarith
end Cube.Fit.Descent
end

/-! ## DescentBits -/
section
/-! Rational-register width for the bounded additive halfspace search.
Each step scans at most the full table. The input parameters L and K are
charged by their values. Partial sums are bounded for every summation order. -/
namespace Cube.Fit.Descent.Bits
open Cube.Fit.Coin Finset
variable {X : Type} [Fintype X] {b c N L K : ℕ} {R : List (Facet X)} {x : X → ℚ}

def Input (b : ℕ) (R : List (Facet X)) : Prop :=
  ∀ r ∈ R, Small b r.b ∧ ∀ i, Small b (r.a i)

lemma invNat_small (k : ℕ) : Small k (1/(k:ℚ)) := by
  rw [one_div]
  have h1 : 1 ≤ 2^k := by have h := Nat.lt_two_pow_self (n:=k);omega
  constructor
  · rw [Rat.num_inv, Rat.den_natCast, Int.natCast_one, mul_one, Int.natAbs_sign]
    split <;> omega
  · rw [Rat.den_inv,Rat.num_natCast,Int.natAbs_natCast]
    split
    · exact h1
    · exact (Nat.lt_two_pow_self (n:=k)).le

omit [Fintype X] in
lemma sum_small {f : X → ℚ} (s : Finset X) (h : ∀ i, Small b (f i)) :
    Small (s.card * (b+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact small0
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.add_mul,one_mul]
    exact ((h i).add ih).mono (by omega)

lemma clip_small {s : ℚ} (h : Small b s) : Small b (clip s) := by
  rcases min_choice (1:ℚ) (max 0 s) with e|e
  · rw [clip,e];exact small1
  rw [clip,e]
  rcases max_choice (0:ℚ) s with g|g
  · rw [g];exact small0
  rw [g];exact h

lemma updates {a z : ℚ} (ha : Small b a) (hz : Small c z) (K : ℕ) :
    Small (b+K+1) (a/K) ∧ Small (c+(b+K+2)) (z-a/K) ∧
    Small (c+(b+K+2)) (clip (z-a/K)) := by
  have h : Small (b+K+1) (a/K) := by rw [div_eq_mul_one_div];exact ha.mul (invNat_small K)
  have g := (hz.sub h).mono (show c+(b+K+1)+1 ≤ c+(b+K+2) by omega)
  exact ⟨h,g,clip_small g⟩

/-- The magnitude budget b allows one extra bit for a power of two.
Two cross-products of operands at this width cost at most twice the width. -/
def width (b d L K N : ℕ) :=
  N*(b+K+2) + (b+L+2) + (b+K+2) + (b+N*(b+K+2)+2) + d*(b+N*(b+K+2)+2)

def RowSafe (w L K : ℕ) (r : Facet X) (x : X → ℚ) :=
  Small w r.b ∧ Small w (r.b + 1/L) ∧ Small w (1/(L:ℚ)) ∧ Small w (1/(K:ℚ)) ∧
  (∀ i, Small w (r.a i) ∧ Small w (r.a i * x i) ∧ Small w (r.a i/K) ∧
    Small w (x i - r.a i/K) ∧ Small w (step K r x i)) ∧
  (∀ s : Finset X, Small w (∑ i ∈ s, r.a i * x i)) ∧
  ((r.b + 1/L).num * ((value r x).den:ℤ)).natAbs ≤ 2^(w+w) ∧
  ((value r x).num * ((r.b + 1/L).den:ℤ)).natAbs ≤ 2^(w+w)

/-- The state and every row evaluated along the run are protected. -/
def SafeRun (w : ℕ) (R : List (Facet X)) (L K : ℕ) : ℕ → (X → ℚ) → Prop
  | 0,x => ∀ i, Small w (x i)
  | n+1,x => (∀ i, Small w (x i)) ∧ (∀ r ∈ R, RowSafe w L K r x) ∧
    match select R L x with
    | none => True
    | some r => SafeRun w R L K n (step K r x)

lemma safe_row (ha : Input b R) (hx : ∀ i, Small (N*(b+K+2)) (x i)) (L : ℕ)
    (r : Facet X) (hr : r ∈ R) : RowSafe (width b (Fintype.card X) L K N) L K r x := by
  let B := N*(b+K+2)
  let W := width b (Fintype.card X) L K N
  obtain ⟨hb,hu⟩ := ha r hr
  have wr : Small W (r.b + 1/L) := (hb.add (invNat_small L)).mono (by unfold W width;omega)
  have hp (i : X) : Small (b+B+1) (r.a i*x i) := (hu i).mul (hx i)
  have hsum (s : Finset X) : Small W (∑ i ∈ s, r.a i*x i) := by
    refine (sum_small s hp).mono ?_
    apply (Nat.mul_le_mul_right _ (card_le_univ s)).trans
    unfold W width B
    rw [Nat.add_assoc _ 1 1];omega
  exact ⟨hb.mono (by unfold width;omega),wr,
    (invNat_small L).mono (by unfold width;omega),(invNat_small K).mono (by unfold width;omega),
    fun i =>
      have hh := updates (hu i) (hx i) K
      ⟨(hu i).mono (by unfold width;omega),(hp i).mono (by unfold width B;omega),
       hh.1.mono (by unfold width;omega),hh.2.1.mono (by unfold width;omega),
       hh.2.2.mono (by unfold width;omega)⟩,
    hsum,cross wr (hsum univ),cross (hsum univ) wr⟩

lemma safe_with_fuel (ha : Input b R) (i n : ℕ) (hi : i+n=N)
    (hx : ∀ j, Small (i*(b+K+2)) (x j)) (L : ℕ) :
    SafeRun (width b (Fintype.card X) L K N) R L K n x ∧
    ∀ j, Small (N*(b+K+2)) (run R L K n x j) := by
  induction n generalizing i x with
  | zero =>
    have h (j) := (hx j).mono (Nat.mul_le_mul_right (b+K+2) (show i ≤ N by omega))
    exact ⟨fun j => (h j).mono (by unfold width;omega),h⟩
  | succ n ih =>
    have h (j) := (hx j).mono (Nat.mul_le_mul_right (b+K+2) (show i ≤ N by omega))
    rw [SafeRun,run]
    cases e : select R L x with
    | none =>
      exact ⟨⟨fun j => (h j).mono (by unfold width;omega),safe_row ha h L,trivial⟩,h⟩
    | some r =>
      have hr := List.mem_of_find?_eq_some e
      have hu (j : X) : Small ((i+1)*(b+K+2)) (step K r x j) := by
        rw [Nat.add_mul,one_mul]
        exact (updates ((ha r hr).2 j) (hx j) K).2.2
      obtain ⟨t,u⟩ := ih (i+1) (by omega) hu
      exact ⟨⟨fun j => (h j).mono (by unfold width;omega),safe_row ha h L,t⟩,u⟩

theorem width_bound (ha : Input b R) (L K : ℕ) :
    let n := limit X K
    SafeRun (width b (Fintype.card X) L K n) R L K n (fun _ => 0) ∧
    ∀ i, Small (n*(b+K+2)) (run R L K n (fun _ => 0) i) :=
  safe_with_fuel ha 0 (limit X K) (zero_add _) (fun _ => small0) L

/-! Each iteration is charged in full even if the search stops early.
A row gets 4d+12 units for reads, products, sums, tolerance and comparison.
A coordinate update gets 12 for reads, division, subtraction, clipping and write. -/
def scanCost (d m : ℕ) := (4*d+12)*m+3
def stepCost (d : ℕ) := 12*d+2

def charge (R : List (Facet X)) (L K : ℕ) : ℕ → (X → ℚ) → ℕ
  | 0,_ => 0
  | n+1,x => scanCost (Fintype.card X) R.length +
    match select R L x with
    | none => 0
    | some r => stepCost (Fintype.card X) + charge R L K n (step K r x)

lemma charge_le (n : ℕ) (x : X → ℚ) :
    charge R L K n x ≤ n*(scanCost (Fintype.card X) R.length + stepCost (Fintype.card X)) := by
  induction n generalizing x with
  | zero => simp [charge]
  | succ n ih =>
    rw [charge,Nat.add_mul,one_mul]
    cases select R L x with
    | none => dsimp only;omega
    | some r =>
      dsimp only
      apply le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih (step K r x)) _) _)
      exact le_of_eq (by ring)

def bitBound (b d m L K : ℕ) :=
  let N := d*K^2+1
  N*(scanCost d m + stepCost d)*tariff (2*width b d L K N)

theorem bit_bound (ha : Input b R) (L K : ℕ) :
    let n := limit X K
    let w := width b (Fintype.card X) L K n
    SafeRun w R L K n (fun _ => 0) ∧
    charge R L K n (fun _ => 0) * tariff (2*w) ≤ bitBound b (Fintype.card X) R.length L K :=
  ⟨(width_bound ha L K).1,Nat.mul_le_mul_right _ (charge_le _ _)⟩
end Cube.Fit.Descent.Bits
end

/-! ## Cuts -/
section
/-! Elementary and hitting cuts of the dual ellipsoid, with the retained family. -/
noncomputable section
open Finset
namespace Cube.Fit
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [Nonempty I]
  {v : I → ℝ} {k : ℝ} {A : I → Finset V}

abbrev DualSpace (I : Type) := (I → ℝ) × (I → ℝ)

def regionSet (A : I → Finset V) (v : I → ℝ) (k : ℝ) (S : Finset (Finset V)) :
    Set (DualSpace I) := {x | Region A v k S x.1 x.2}



/-- Elementary checks and the original hitting inequalities, oriented so
a strictly positive residual means a violated cut. -/
inductive Cut (V I : Type)
  | left (i : I)
  | right (i : I)
  | pCost
  | qCost
  | slice (E : Finset V)

def residual (A : I → Finset V) (v : I → ℝ) (k : ℝ) (x : DualSpace I) : Cut V I → ℝ
  | .left i => -x.1 i
  | .right i => -x.2 i
  | .pCost => 78*k - dot x.1 v
  | .qCost => dot x.2 v - 1
  | .slice E => score A x.1 x.2 E

def Cut.test (E₀ : Finset V) : Cut V I → Finset V
  | .slice E => E
  | _ => E₀

def retained (E₀ : Finset V) (cuts : ℕ → Cut V I) (T : ℕ) : Finset (Finset V) :=
  insert E₀ ((range T).image (fun j => (cuts j).test E₀))

omit [Fintype V] [Fintype I] [Nonempty I] in
theorem retained_count (E₀ : Finset V) (cuts : ℕ → Cut V I) (T : ℕ) :
    (retained E₀ cuts T).card ≤ T + 1 := by
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (card_image_le.trans (card_range T).le) _

omit [Fintype V] [Nonempty I] in
theorem retained_ok {E₀ : Finset V} {cuts : ℕ → Cut V I} {T j : ℕ} {x : DualSpace I}
    (hj : j < T) (hx : x ∈ regionSet A v k (retained E₀ cuts T)) :
    residual A v k x (cuts j) ≤ 0 := by
  obtain ⟨hp,hq,hpv,hqv,hs⟩ := hx
  cases h : cuts j with
  | left i => exact neg_nonpos.mpr (hp i)
  | right i => exact neg_nonpos.mpr (hq i)
  | pCost => exact sub_nonpos.mpr hpv
  | qCost => exact sub_nonpos.mpr hqv
  | slice E =>
      apply hs E
      exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr hj,by simp [h,Cut.test]⟩)


end Cube.Fit
end
end

/-! ## Center -/
section
/-! A total cut procedure on arbitrary rational centers. The §6 contract
    allows q·v ≤ 1 directly, so no potentially zero divisor is needed. -/
open Finset
namespace Cube.Fit
variable {V I : Type} [DecidableEq V] [Fintype I]

def qdot (a b : I → ℚ) := ∑ i, a i * b i
def firstNeg (js : List I) (p : I → ℚ) := js.find? fun i => decide (p i < 0)
def checkCenter (js : List I) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) (p q : I → ℚ) : Cut V I :=
  match firstNeg js p, firstNeg js q with
  | some j, _ => .left j
  | none, some j => .right j
  | none, none =>
    if qdot p v < 78*k then .pCost
    else if 1 < qdot q v then .qCost
    else .slice (sep p q)

lemma qdot_cast (a b : I → ℚ) :
    (qdot a b:ℝ) = dot (fun i => (a i:ℝ)) (fun i => (b i:ℝ)) := by
  simp [qdot,dot,Rat.cast_sum]

omit [Fintype I] in
lemma none_neg {js : List I} {p : I → ℚ} (hj : ∀ j, j ∈ js) (h : firstNeg js p = none) :
    ∀ i, 0 ≤ (p i:ℝ) := by
  intro i
  have u := List.find?_eq_none.mp h i (hj i)
  simpa using u

omit [Fintype I] in
lemma some_neg {js : List I} {p : I → ℚ} {i : I} (h : firstNeg js p = some i) :
    0 < -(p i:ℝ) := by
  unfold firstNeg at h
  have hb := List.find?_some h
  have u : p i < 0 := by simpa using hb
  exact neg_pos.mpr (by exact_mod_cast u)

theorem checkCenter_spec {js : List I} {A : I → Finset V} {v : I → ℚ} {k : ℚ}
    {sep : (I → ℚ) → (I → ℚ) → Finset V} (hj : ∀ j, j ∈ js)
    (hs : Project.Separates A v k sep) (p q : I → ℚ) :
    (checkCenter js v k sep p q).test (univ.biUnion A) ⊆ univ.biUnion A ∧
    0 < residual A (fun j => (v j:ℝ)) k
      (fun j => (p j:ℝ),fun j => (q j:ℝ)) (checkCenter js v k sep p q) := by
  unfold checkCenter
  cases hp : firstNeg js p with
  | some i => exact ⟨Subset.rfl,some_neg hp⟩
  | none =>
    cases hq : firstNeg js q with
    | some i => exact ⟨Subset.rfl,some_neg hq⟩
    | none =>
      dsimp only
      split
      · rename_i h
        refine ⟨Subset.rfl,sub_pos.mpr ?_⟩
        rw [← qdot_cast]
        exact_mod_cast h
      · rename_i h
        split
        · rename_i e
          refine ⟨Subset.rfl,sub_pos.mpr ?_⟩
          rw [← qdot_cast]
          exact_mod_cast e
        · rename_i e
          apply hs p q (none_neg hj hp) (none_neg hj hq)
          · rw [← qdot_cast];exact_mod_cast le_of_not_gt h
          · rw [← qdot_cast];exact_mod_cast le_of_not_gt e
end Cube.Fit
end

/-! ## ProjectBits -/
section
/-! Width of the rational requests to the §6 oracle in the projected solver.
A long deficit vector can be large, but it is updated by adding a *fresh*
bounded rational column independent of past arithmetic. Thus the width of
the state is linear in the number of rounds. -/
open Finset
namespace Cube.Fit.Coin

lemma Small.inv {b : ℕ} {x : ℚ} (h : Small b x) : Small b x⁻¹ := by
  constructor
  · rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_sign,Int.natAbs_natCast]
    split
    · simp
    · simpa using h.2
  · rw [Rat.den_inv]
    split
    · simp [Nat.one_le_pow]
    · exact h.1

lemma Small.div {a b : ℕ} {x y : ℚ} (h : Small a x) (g : Small b y) :
    Small (a+b+1) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul g.inv

lemma Small.nonneg {b : ℕ} {x : ℚ} (h : Small b x) : Small b (max 0 x) := by
  rcases le_total 0 x with e|e
  · rwa [max_eq_right e]
  · rw [max_eq_left e]
    exact small0

lemma Small.sum {I : Type} {f : I → ℚ} {b : ℕ} (s : Finset I) (h : ∀ i, Small b (f i)) :
    Small (s.card*(b+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact small0
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi]
    apply ((h i).add ih).mono
    rw [Nat.add_mul,Nat.one_mul]
    omega

lemma Small.nat (m : ℕ) : Small m (m:ℚ) := by
  constructor
  · simpa using (Nat.lt_two_pow_self (n:=m)).le
  · simp [Nat.one_le_pow]

end Cube.Fit.Coin

namespace Cube.Fit.Project
open Cube.Fit.Coin
variable {V I : Type} [DecidableEq V] [Fintype I]
  {A : I → Finset V} {v a b : I → ℚ} {k : ℚ} {d s : ℕ}
  {sep : (I → ℚ) → (I → ℚ) → Finset V}

def debt (d m T : ℕ) := T*(4*d+m+40)
def queryWidth (d m T : ℕ) :=
  let r := debt d m T
  let u := m*(r+1)+(d+m+16)+1
  let c := r+u+1
  c+d+1+m*(c+1)+1

lemma width_bits (m : ℕ) (hk : Small d k) : Small (d+m+16) (width m k) := by
  have h : Small 14 (78*157:ℚ) := by unfold Coin.Small; decide +kernel
  apply ((h.mul hk).mul (Small.nat m)).mono
  omega

lemma target_bits (hk : Small d k) : Small (d+9) (target k) := by
  have h : Small 8 (157/2:ℚ) := by unfold Coin.Small; decide +kernel
  apply (h.mul hk).mono
  omega

lemma label_bits (hv : ∀ i, Small d (v i)) (A : I → Finset V) (E : Finset V) :
    Small d (lightest A v E) := by
  unfold lightest
  split
  · rename_i h
    obtain ⟨i,_,he⟩ := mem_image.mp (show (labels A v E).min' h ∈ labels A v E from min'_mem _ _)
    rw [← he];exact hv i
  · exact small0

lemma respond_bits (hv : ∀ i, Small d (v i)) (hk : Small d k)
    (A : I → Finset V) (sep : (I → ℚ) → (I → ℚ) → Finset V) (a b : I → ℚ) :
    Small (2*d+Fintype.card I+17) (respond A v k sep a b).2 := by
  unfold respond
  split
  · dsimp only
    exact ((width_bits (Fintype.card I) hk).mul (label_bits hv A _)).mono (by omega)
  · exact small0

lemma col_bits (hv : ∀ i, Small d (v i)) (hk : Small d k)
    (A : I → Finset V) (sep : (I → ℚ) → (I → ℚ) → Finset V) (a b : I → ℚ) (i : I) :
    Small (3*d+Fintype.card I+19) (column A v (respond A v k sep a b) i) := by
  have hy : Small 0 (yes (respond A v k sep a b).1 (A i)) := by
    unfold yes
    split
    · exact small1
    · exact small0
  exact (((respond_bits hv hk A sep a b).div (hv i)).mul hy).mono (by omega)

lemma state_bits (hv : ∀ i, Small d (v i)) (hk : Small d k)
    (A : I → Finset V) (sep : (I → ℚ) → (I → ℚ) → Finset V) (T : ℕ) :
    let r := debt d (Fintype.card I) T
    let z := run A v k sep T
    ∀ i, Small r (z.a i) ∧ Small r (z.b i) := by
  induction T with
  | zero => exact fun _ => ⟨small0,small0⟩
  | succ T ih =>
    dsimp only
    intro i
    let z := run A v k sep T
    have hu := col_bits hv hk A sep z.a z.b i
    have he (x : ℚ) {t : ℕ} (h : Small t x) (lt : t ≤ debt d (Fintype.card I) (T+1)) :
        Small (debt d (Fintype.card I) (T+1)) (max 0 x) := h.nonneg.mono lt
    refine ⟨he _ ((ih i).1.add ((small1 (b:=0)).sub hu)) ?_,
      he _ ((ih i).2.add (hu.sub (target_bits hk))) ?_⟩ <;>
      unfold debt <;> rw [Nat.add_mul,Nat.one_mul] <;> omega

def request (v : I → ℚ) (k : ℚ) (a b : I → ℚ) : (I → ℚ) × (I → ℚ) :=
  let c := fun i => b i + total a / width (Fintype.card I) k
  (normalize v (total c) a, normalize v (total c) c)

lemma respond_eq (A : I → Finset V) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) (a b : I → ℚ) :
    respond A v k sep a b =
      if target k * total b < total a then
        let r := request v k a b
        let E := sep r.1 r.2
        (E, width (Fintype.card I) k * lightest A v E)
      else (∅,0) := rfl

theorem query_bits (hv : ∀ i, Small d (v i)) (hk : Small d k)
    (A : I → Finset V) (sep : (I → ℚ) → (I → ℚ) → Finset V) (T : ℕ) :
    let D := queryWidth d (Fintype.card I) T
    let z := run A v k sep T
    let r := request v k z.a z.b
    ∀ i, Small D (r.1 i) ∧ Small D (r.2 i) := by
  let m := Fintype.card I
  let z := run A v k sep T
  let a := debt d m T
  let u := m*(a+1)+(d+m+16)+1
  let b := fun i => z.b i + total z.a / width m k
  have h := state_bits hv hk A sep T
  have hA : Small (m*(a+1)) (total z.a) := by
    rw [show m = (univ : Finset I).card from card_univ.symm]
    exact Small.sum univ fun j => (h j).1
  have hB (i : I) : Small (a+u+1) (b i) := (h i).2.add (hA.div (width_bits m hk))
  have hD : Small (m*(a+u+1+1)) (total b) := by
    rw [show m = (univ : Finset I).card from card_univ.symm]
    exact Small.sum univ hB
  dsimp only
  intro i
  exact ⟨((((h i).1.mono (c:=a+u+1) (by unfold a m;omega)).div (hv i)).div hD),
    ((hB i).div (hv i)).div hD⟩
end Cube.Fit.Project
end

/-! ## RationalSize -/
section
/-! Syntactic LP sizes. Each variable reference, coefficient, addition, or
    scalar multiplication counts as a node. Bit lengths are a separate issue. -/
namespace Cube.Fit.RLP
open Expr
variable {X I V J : Type}

def nodes : Expr X → ℕ
  | .num _ | .var _ => 1
  | .add a b => nodes a + nodes b + 1
  | .mul _ a => nodes a + 2

def weight : Rows X → ℕ
  | [] => 0
  | a :: P => nodes a + weight P

@[simp] lemma weight_leE (a b : Expr X) :
    weight (leE a b) = nodes b + (nodes a + 2) + 1 := by simp [weight,leE,nodes]
@[simp] lemma weight_append (P Q : Rows X) :
    weight (P ++ Q) = weight P + weight Q := by
  induction P with
  | nil => simp [weight]
  | cons x l ih => simp [weight,ih,add_assoc]
lemma weight_allE (l : List J) (f : J → Rows X) (N : ℕ) (hf : ∀ j, weight (f j) ≤ N) :
    weight (allE l f) ≤ l.length * N := by
  induction l with
  | nil => simp [allE,weight]
  | cons j l ih =>
    change weight (f j ++ allE l f) ≤ (l.length + 1)*N
    rw [weight_append,Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add ih (hf j)

lemma nodes_sumE (l : List J) (f : J → Expr X) (N : ℕ) (hf : ∀ j, nodes (f j) ≤ N) :
    nodes (sumE l f) ≤ 1 + l.length * (N+1) := by
  induction l with
  | nil => simp [sumE,nodes]
  | cons j l ih =>
    change nodes (add (f j) (sumE l f)) ≤ 1+(l.length+1)*(N+1)
    rw [nodes,Nat.add_mul,one_mul]
    have h := hf j
    omega

lemma filtered_n {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length ≤ l.length := List.length_filter_le _ _

variable [DecidableEq V]

lemma size_pair (vs : List V) (A : I → Finset V) (s : ℚ) (b c : I) :
    weight (pairConstraints vs A s b c) ≤ 5 + vs.length*5 := by
  unfold pairConstraints
  rw [weight_append]
  exact Nat.add_le_add (by simp [nodes])
    ((weight_allE _ _ 5 (fun _ => by simp [nodes])).trans
      (Nat.mul_le_mul_right _ (filtered_n _ _)))

lemma size_row (vs : List V) (js : List I) (A : I → Finset V) (v t : I → ℚ) (j : I) :
    weight (rowConstraints vs js A v t j) ≤
      vs.length * 10 + vs.length * 5 + (5 + vs.length*2) + (5 + vs.length*2) +
        js.length * (5 + vs.length*2) := by
  unfold rowConstraints
  simp only [weight_append]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_) ?_
  · exact weight_allE _ _ _ fun _ => by simp [nodes]
  · exact (weight_allE _ _ 5 (fun _ => by simp [nodes])).trans
      (Nat.mul_le_mul_right _ (filtered_n _ _))
  · rw [weight_leE,nodes]
    have h := nodes_sumE vs (fun i => var (yIndex j i)) 1 (fun _ => le_rfl)
    omega
  · rw [weight_leE,nodes]
    have h := nodes_sumE vs (fun i => var (yIndex j i)) 1 (fun _ => le_rfl)
    omega
  · apply weight_allE
    intro b
    rw [weight_leE,nodes,rowSum]
    have h := nodes_sumE (vs.filter fun i => i ∈ A b) (fun i => var (yIndex j i)) 1
      (fun _ => le_rfl)
    have g := filtered_n vs (fun i => i ∈ A b)
    omega

/-- Upper bound in numbers of vertices, sample rows and distinct scales. -/
def lpSize (n m L : ℕ) :=
  L * (n*5 + m*(m*(5+n*5))) +
    m * (n * 10 + n * 5 + (5+n*2) + (5+n*2) + m*(5+n*2)) +
    (5 + L * (4 + m*(4 + m*4)))

theorem size_lpRows (vs : List V) (js : List I) (ts : List ℚ) (A : I → Finset V)
    (v t q : I → ℚ) :
    weight (lpRows vs js ts A v t q) ≤ lpSize vs.length js.length ts.length := by
  unfold lpRows lpSize
  simp only [weight_append]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · apply weight_allE
    intro s
    rw [weight_append]
    exact Nat.add_le_add (weight_allE _ _ _ fun _ => by simp [nodes]) <|
      weight_allE _ _ _ fun b => weight_allE _ _ _ fun c => size_pair _ _ s b c
  · exact weight_allE _ _ _ (size_row vs js A v t)
  · rw [weight_leE,nodes]
    let bdy (s : ℚ) := mul s (sumE js fun b => mul (q b)
      (sumE js fun c => mul (q c) (var (dIndex (V:=V) s b c))))
    have h (s : ℚ) : nodes (bdy s) ≤ 3 + js.length*(4 + js.length*4) := by
      have h1 (b : I) : nodes (mul (q b)
          (sumE js fun c => mul (q c) (var (dIndex (V:=V) s b c)))) ≤ 3 + js.length*4 := by
        rw [nodes]
        have h2 := nodes_sumE js (fun c => mul (q c) (var (dIndex (V:=V) s b c))) 3
          (fun _ => le_rfl)
        omega
      unfold bdy
      rw [nodes]
      have h2 := nodes_sumE js _ _ h1
      rw [show 3 + js.length*4 + 1 = 4+js.length*4 by omega] at h2
      omega
    have h3 := nodes_sumE ts bdy _ h
    rw [show 3 + js.length*(4 + js.length*4) + 1 = 4 + js.length*(4 + js.length*4) by omega] at h3
    change 1+(nodes (sumE ts bdy)+2)+1 ≤ _
    omega

theorem size_traceRows (js : List I) (S : List (Finset V)) (A : I → Finset V) (v : I → ℚ)
    (K : ℚ) :
    weight (traceRows js S A v K) ≤ S.length*5 + js.length*(10 + S.length*4) := by
  unfold traceRows
  rw [weight_append]
  refine Nat.add_le_add (weight_allE _ _ _ fun _ => by simp [nodes]) ?_
  apply weight_allE
  intro j
  rw [weight_append,weight_leE,weight_leE,nodes,nodes,hitSum]
  have h := nodes_sumE (S.filter fun E => (A j ∩ E).Nonempty) var 1 (fun _ => le_rfl)
  have hl := filtered_n S (fun E => (A j ∩ E).Nonempty)
  omega
end Cube.Fit.RLP
end

/-! ## RoundBits -/
section
/-! Bit width validation for the rational specialization. The arithmetic tariff
is shared with the conditional expectation procedure. -/
namespace Cube.Fit.Round
open Coin

variable {I : Type} {a b c k m N W : ℕ} {x : ℚ} {v : I → ℚ}

theorem small_inv (h : Small a x) : Small a (x⁻¹) := by
  constructor
  · rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_natCast]
    have he : x.num.sign.natAbs ≤ 1 := by rw [Int.natAbs_sign];split <;> omega
    exact (Nat.mul_le_mul he h.2).trans (by simp)
  · rw [Rat.den_inv]
    split
    · exact Nat.one_le_pow _ _ (by decide)
    · exact h.1

lemma small_power (k : ℕ) : Small k ((2:ℚ)^k) := by
  have e : (2:ℚ)^k = ((2^k:ℕ):ℚ) := by norm_cast
  rw [e]
  simp [Coin.Small,Nat.one_le_pow]

lemma small1000 : Small 10 1000 := by unfold Coin.Small; decide

/-- Each minimum in a scan returns its argument or a sample value.
Thus it incurs no accumulation of numerator lengths. -/
lemma scan_small (hv : ∀ i, Small b (v i)) (hx : Small b x) (B : ℚ) (rows : List I) :
    Small b (scan v B x rows).out := by
  rcases scan_origin v B rows x with e|⟨j,e,_⟩
  · rw [e];exact hx
  · rw [e];exact hv j

def scanOK (W : ℕ) (v : I → ℚ) (B x : ℚ) (rows : List I) :=
  Small W x ∧ Small W B ∧ (∀ i, Small W (v i) ∧ Small W (B * v i)) ∧
  ∀ l : List I, l.length ≤ rows.length → Small W (scan v B x l).out

def iterOK (W : ℕ) (v : I → ℚ) (B : ℚ) (rows : List I) : ℕ → ℚ → Prop
  | 0, x => Small W x
  | k+1, x => scanOK W v B x rows ∧ iterOK W v B rows k (scan v B x rows).out

lemma iter_width {B : ℚ} (hv : ∀ i, Small b (v i)) (hx : Small b x)
    (hb : Small c B) (hW : c+b+1 ≤ W) (rows : List I) (k : ℕ) :
    iterOK W v B rows k x := by
  induction k generalizing x with
  | zero => exact hx.mono (by omega)
  | succ k ih =>
    refine ⟨⟨hx.mono (by omega),hb.mono (by omega),fun i =>
      ⟨(hv i).mono (by omega),(hb.mul (hv i)).mono hW⟩,
      fun l _ => (scan_small hv hx B l).mono (by omega)⟩,?_⟩
    exact ih (scan_small hv hx B rows)

def seekOK (W : ℕ) : ℕ → ℚ → ℚ → Prop
  | 0, x, w => Small W x ∧ Small W w
  | k+1, x, w =>
    Small W x ∧ Small W w ∧ Small W (w/2) ∧
    (if x ≤ w/2 then seekOK W k x (w/2) else seekOK W k (x-w/2) (w/2))

lemma seek_width (hx : Small a x) (hW : a + k*(k+1) + k ≤ W) :
    seekOK W k x (2^k) := by
  induction k generalizing x a with
  | zero => exact ⟨hx.mono (by omega),(small_power 0).mono (Nat.zero_le _)⟩
  | succ k ih =>
    rw [seekOK,show (2:ℚ)^(k+1)/2 = 2^k by rw [pow_succ];ring]
    refine ⟨hx.mono (by omega),(small_power _).mono (by omega),
      (small_power k).mono (by omega),?_⟩
    split
    · exact ih hx (by nlinarith)
    · exact ih (hx.sub (small_power k)) (by nlinarith)

/-- A generous polynomial bound for every rational input, result or
intermediate in a single row, measured by the shared magnitude convention. -/
def bitWidth (b N : ℕ) :=
  let H := 10 + N*(11+N)
  2*b+N+20 + H*(H+1)+H

def processOK (W : ℕ) (v : I → ℚ) (rows : List I) (m : ℕ) (i : I) :=
  iterOK W v (1000*m) rows m (v i) ∧
  Small W (key v rows m i) ∧
  Small W (1000*v i) ∧
  (∀ j ≤ bits m, Small W (span ℚ j).out) ∧
  seekOK W (bits m) (1000*v i/key v rows m i) (span ℚ (bits m)).out

lemma process_width (hv : ∀ i, Small b (v i)) (rows : List I) (i : I)
    (hm : m ≤ N) :
    processOK (bitWidth b N) v rows m i := by
  have he : Small m (m:ℚ) := by
    have hn : m ≤ 2^m := (Nat.lt_two_pow_self (n:=m)).le
    simp [Coin.Small,Nat.one_le_pow,hn]
  have hk : Small b (key v rows m i) := by
    obtain ⟨j,ej⟩ := iterate_origin v (1000*m) rows m i
    unfold key
    rw [ej]
    exact hv j
  have hl := small1000.mul (hv i)
  have hs : Small (10+b+1+b+1) (1000*v i/key v rows m i) := by
    rw [div_eq_mul_inv]
    exact hl.mul (small_inv hk)
  have hb := (bits_polynomial m).trans
    (Nat.add_le_add_left (Nat.mul_le_mul hm (Nat.add_le_add_left hm 11)) 10)
  refine ⟨iter_width hv (hv i) (small1000.mul he) (by simp only [bitWidth];omega) rows m,
    hk.mono (by simp only [bitWidth];omega),
    hl.mono (by simp only [bitWidth];omega),?_,?_⟩
  · intro j hj
    rw [(span_spec _).1]
    exact (small_power j).mono (by simp only [bitWidth];omega)
  · rw [(span_spec _).1]
    apply seek_width hs
    have he' := Nat.mul_le_mul hb (Nat.add_le_add_right hb 1)
    simp only [bitWidth]
    omega

open Finset

/-- Every comparison can use two products of input-width numbers.
Charge the rational-register tariff for each arithmetic operation and comparison.
The number of control iterations is determined by the two list lengths and
the binary depth. -/
theorem rational_cost [DecidableEq I] (hv : ∀ i, Small b (v i))
    (rows : List I) (hm : m ≤ rows.length) :
    let N := rows.length
    let W := bitWidth b N
    (∀ i, processOK W v rows m i) ∧
    (∑ i ∈ rows.toFinset, ((process v rows m i).ops + (process v rows m i).cmp)) *
      tariff W ≤ (N * (7*N^2 + 44*N + 44)) * tariff W :=
  ⟨fun i => process_width hv rows i hm, Nat.mul_le_mul_right _ (full_cost v rows m hm)⟩

end Cube.Fit.Round
end

/-! ## Sparse -/
section
/-! ## Sparse output cost after recovery

The input is a table of retained atoms indexed by block and local test.
An entry (z,E) has a predicted coefficient z w(z,E)/(99 k). Duplicate
E's across groups are allowed. Neither evaluation nor storage calls for
enumerating the full powerset. Each prediction recomputes the scaled
coefficients while streaming over this table.

As in CoinCost, each scalar load or arithmetic operation costs one
arithmetic step. The indicator of E hitting a query T is one loaded bit.
A separate incidence scan can compute each bit by at most n coordinate
checks. The exact-real model counts scalar operations. The rational model
additionally charges the same polynomial width tariff as CoinCost.
-/
noncomputable section
namespace Cube.Fit.Sparse
open Finset Cube.Stat Cube.Fit.Coin
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
  {v L : I → ℝ} {y : I → ℕ} {m K b : ℕ}
  {w : ℝ → Finset V → ℝ} {S : ℝ → Finset (Finset V)}

abbrev Atom (V : Type) := Σ _ : ℝ, Finset V
def table (v L : I → ℝ) (S : ℝ → Finset (Finset V)) : Finset (Atom V) :=
  (keys v L).sigma S

omit [Fintype V] [DecidableEq V] in
theorem table_size (g : Groups v L y m) (size : ∀ z ∈ keys v L, (S z).card ≤ K) :
    (table v L S).card ≤ m*K := by
  have hk : (keys v L).card ≤ m := card_image_le.trans g.size
  rw [table,card_sigma]
  apply le_trans (sum_le_card_nsmul _ _ K size)
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right K hk

theorem table_sum (hw : ∀ z ∈ keys v L, ∀ E, E ∉ S z → w z E = 0)
    (T : Finset V) :
    (∑ a ∈ table v L S, a.1 * w a.1 a.2 * hit a.2 T) = coverage (assemble v L w) T := by
  rw [covered_sum,table,sum_sigma]
  apply sum_congr rfl
  intro z hz
  simp only [coverage,mul_sum,mul_assoc]
  exact sum_subset (subset_univ _) fun E _ he => by simp [hw z hz E he]

def queryR (w : ℝ → Finset V → ℝ) (T : Finset V) : List (Atom V) → ℝ × ℕ
  | [] => (0,1)
  | a :: as =>
    let t := queryR w T as
    (a.1 * w a.1 a.2 * hit a.2 T + t.1, t.2 + 6)

def evalR (l : List (Atom V))
    (w : ℝ → Finset V → ℝ) (k : ℝ) (T : Finset V) : ℝ × ℕ :=
  let t := queryR w T l
  (t.1 / (99*k), t.2 + 4)

omit [Fintype V] in
lemma queryR_check (w : ℝ → Finset V → ℝ) (T : Finset V) (l : List (Atom V))
    (h : l.Nodup) :
    (queryR w T l).1 = ∑ a ∈ l.toFinset, a.1 * w a.1 a.2 * hit a.2 T ∧
    (queryR w T l).2 = 1 + 6*l.length := by
  classical
  induction l with
  | nil => simp [queryR]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    obtain ⟨e,r⟩ := ih hl
    rw [List.toFinset_cons, sum_insert (by simpa using ha)]
    simp only [queryR,e,r,List.length_cons]
    exact ⟨trivial,by omega⟩

theorem real_prediction (l : List (Atom V)) (hn : l.Nodup) (he : l.toFinset = table v L S)
    (g : Groups v L y m) (size : ∀ z ∈ keys v L, (S z).card ≤ K)
    (hw : ∀ z ∈ keys v L, ∀ E, E ∉ S z → w z E = 0) (k : ℝ) (T : Finset V) :
    (evalR l w k T).1 = predict (assemble v L w) k T ∧
    (evalR l w k T).2 ≤ 5 + 6*(m*K) := by
  obtain ⟨e,c⟩ := queryR_check w T l hn
  rw [he,table_sum hw] at e
  rw [← List.toFinset_card_of_nodup hn,he] at c
  simp only [evalR,predict,e,c]
  exact ⟨trivial,by have := table_size g size; omega⟩

def indicator (E T : Finset V) : ℚ := if (T ∩ E).Nonempty then 1 else 0

def queryQ (b : ℕ) (r : ℝ → ℚ) (u : ℝ → Finset V → ℚ)
    (T : Finset V) : List (Atom V) → Meter
  | [] => read b 0
  | a :: as =>
    join (· + ·)
      (join (· * ·) (join (· * ·) (read b (r a.1)) (read b (u a.1 a.2)))
        (read b (indicator a.2 T)))
      (queryQ b r u T as)

def evalQ (b : ℕ) (l : List (Atom V))
    (r : ℝ → ℚ) (u : ℝ → Finset V → ℚ) (k : ℕ) (T : Finset V) : Meter :=
  join (· * ·) (queryQ b r u T l)
    (read b ((↑(99*k) : ℚ)⁻¹))

lemma small_nat_inv (k : ℕ) (hk : k ≤ 2^b) : Small b ((k : ℚ)⁻¹) := by
  by_cases h : k = 0
  · rw [h,Nat.cast_zero, inv_zero];exact small0
  have hp : (0:ℤ) < (k:ℤ) := by omega
  constructor
  · rw [Rat.num_inv,Rat.num_natCast,Rat.den_natCast,Int.sign_eq_one_of_pos hp]
    simp [Nat.one_le_pow]
  · rw [Rat.den_inv,Rat.num_natCast,ite_eq_right hp.ne',Int.natAbs_natCast]
    exact hk

omit [Fintype V] in
lemma queryQ_check (r : ℝ → ℚ) (u : ℝ → Finset V → ℚ) (w : ℝ → Finset V → ℝ)
    (T : Finset V) (l : List (Atom V))
    (h : ∀ a ∈ l, (r a.1:ℝ) = a.1 ∧ (u a.1 a.2:ℝ) = w a.1 a.2 ∧
      Small b (r a.1) ∧ Small b (u a.1 a.2)) :
    ((queryQ b r u T l).val:ℝ) = (queryR w T l).1 ∧
    (queryQ b r u T l).ops = (queryR w T l).2 ∧ Safe b (queryQ b r u T l) := by
  induction l with
  | nil =>
    refine ⟨?_,rfl,safe_read small0⟩
    simp [queryR,queryQ,Coin.read]
  | cons a l ih =>
    obtain ⟨hr,hu,sr,su⟩ := h a (List.mem_cons_self ..)
    obtain ⟨et,ct,st⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have sb : Small b (indicator a.2 T) := by
      unfold indicator
      split
      · exact small1
      · exact small0
    have eb : (indicator a.2 T:ℝ) = hit a.2 T := by
      unfold indicator hit
      split <;> simp
    refine ⟨?_,?_,safe_join Small.add (safe_join Small.mul
      (safe_join Small.mul (safe_read sr) (safe_read su)) (safe_read sb)) st⟩
    · simp only [queryQ,queryR,join,Coin.read,Rat.cast_add,Rat.cast_mul,hr,hu,eb,et]
    · simp only [queryQ,queryR,join,Coin.read,ct];omega

/-- Bit complexity of prediction with a returned support of K tests per
    block. The normalized coefficient 1/(99k) is included as a scalar load.
    Each rational operation is charged 64(w+2)^3 for a width bound w.
    The input block keys and returned weights must fit in b bits each. -/
theorem rational_prediction (l : List (Atom V)) (hn : l.Nodup) (he : l.toFinset = table v L S)
    (g : Groups v L y m) (size : ∀ z ∈ keys v L, (S z).card ≤ K)
    (hw : ∀ z ∈ keys v L, ∀ E, E ∉ S z → w z E = 0)
    (r : ℝ → ℚ) (u : ℝ → Finset V → ℚ) (k : ℕ) (hk : 99*k ≤ 2^b)
    (h : ∀ a ∈ table v L S, (r a.1:ℝ) = a.1 ∧ (u a.1 a.2:ℝ) = w a.1 a.2 ∧
      Small b (r a.1) ∧ Small b (u a.1 a.2)) (T : Finset V) :
    let d := evalQ b l r u k T
    let B := 3 + 6*(m*K)
    (d.val:ℝ) = predict (assemble v L w) k T ∧
    Safe b d ∧ d.ops ≤ B ∧ d.width ≤ (b+1)*B ∧
    d.ops * (64*(d.width+2)^3) ≤ B * (64*((b+1)*B+2)^3) := by
  obtain ⟨e,c⟩ := queryR_check w T l hn
  rw [he,table_sum hw] at e
  rw [← List.toFinset_card_of_nodup hn,he] at c
  obtain ⟨et,ct,st⟩ := queryQ_check r u w T l (b:=b)
    (fun a ha => h a (he ▸ List.mem_toFinset.mpr ha))
  let d := evalQ b l r u k T
  let B := 3 + 6*(m*K)
  have hs : Safe b d := safe_join Small.mul st (safe_read (small_nat_inv _ hk))
  have ho : d.ops ≤ B := by
    change (queryQ b r u T l).ops + 1 + 1 ≤ 3 + 6*(m*K)
    have le : (table v L S).card ≤ m*K := table_size g size
    omega
  have hwid := hs.2.trans (Nat.mul_le_mul_left _ ho)
  refine ⟨?_,hs,ho,hwid,Nat.mul_le_mul ho (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hwid 2) 3))⟩
  change (((queryQ b r u T l).val * ((↑(99*k):ℚ)⁻¹):ℚ) : ℝ) =
    predict (assemble v L w) k T
  rw [Rat.cast_mul,et,e,Rat.cast_inv,Rat.cast_natCast,predict,div_eq_mul_inv]
  norm_num



/-- Coordinate-by-coordinate scan of masks. One indexed read for each
    of two mask bits, one conjunction and one disjunction per coordinate. -/
def scan (E T : Finset V) : List V → Bool × ℕ
  | [] => (false,1)
  | i :: l =>
    let r := scan E T l
    ((decide (i ∈ E) && decide (i ∈ T)) || r.1, r.2 + 4)

omit [Fintype V] in
lemma scan_spec (E T : Finset V) (l : List V) :
    ((scan E T l).1 = true ↔ ∃ i ∈ l, i ∈ E ∧ i ∈ T) ∧
    (scan E T l).2 = 1 + 4 * l.length := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    simp only [scan,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      ih.1, ih.2, List.length_cons,List.mem_cons]
    constructor
    · constructor
      · rintro (h|⟨j,hj,hjt⟩)
        · exact ⟨i,Or.inl rfl,h⟩
        · exact ⟨j,Or.inr hj,hjt⟩
      · rintro ⟨j,hj,hjt⟩
        rcases hj with rfl|h
        · exact Or.inl hjt
        · exact Or.inr ⟨j,h,hjt⟩
    · omega

theorem scan_cost (E T : Finset V) (l : List V) (hn : l.Nodup)
    (he : l.toFinset = univ) :
    (if (scan E T l).1 = true then (1:ℝ) else 0) = hit E T ∧
    (scan E T l).2 = 1 + 4 * Fintype.card V := by
  have h : ∀ i : V, i ∈ l := fun i => List.mem_toFinset.mp (he.symm ▸ mem_univ i)
  obtain ⟨e,c⟩ := scan_spec E T l
  have hh : (scan E T l).1 = true ↔ (T ∩ E).Nonempty := by
    rw [e]
    constructor
    · rintro ⟨i,_,hE,hT⟩
      exact ⟨i,mem_inter.mpr ⟨hT,hE⟩⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,h i,(mem_inter.mp hi).2,(mem_inter.mp hi).1⟩
  rw [← List.toFinset_card_of_nodup hn,he,card_univ] at c
  exact ⟨by simp only [hit,hh],c⟩

end Cube.Fit.Sparse
end
end

/-! ## Volume -/
section
/-! ## Outer radius, denominator bounds and Euclidean volume in §7

The volume implication below applies to any enclosing sequence satisfying
the stated decrease. The rounding and computation of such a sequence
are distinct algorithmic obligations. -/
noncomputable section
open Finset
namespace Cube.Fit
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [Nonempty I]
  {v : I → ℝ} {k a : ℝ} {A : I → Finset V} {S : Finset (Finset V)} {b : ℕ}

/-- Rational input model, positive rows. The numerator and denominator
    separately fit the common upper bound. A reduced fraction is unnecessary. -/
def LabelSize (v : I → ℝ) (b : ℕ) : Prop :=
  ∀ i, ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ s ≤ 2^b ∧ t ≤ 2^b ∧ v i = (s:ℝ) / t

def outerRadius (m : ℕ) (a : ℝ) := 2*(m:ℝ)/a
def radiusBits (m b : ℕ) := 13 + 3*m + 2*b
def cutCount (m b : ℕ) := 4*(2*m)*(radiusBits m b * (2*m) + 1)

omit [Fintype I] [Nonempty I] in
lemma LabelSize.range (h : LabelSize v b) (i : I) :
    1 / (2:ℝ)^b ≤ v i ∧ v i ≤ (2:ℝ)^b := by
  obtain ⟨s,t,hs,ht,hs',ht',he⟩ := h i
  rw [he]
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  have hs2 : (s:ℝ) ≤ 2^b := by exact_mod_cast hs'
  have ht2 : (t:ℝ) ≤ 2^b := by exact_mod_cast ht'
  exact ⟨(one_div_le_one_div_of_le ht0 ht2).trans (div_le_div_of_nonneg_right hs1 ht0.le),
    (div_le_div_of_nonneg_right hs2 ht0.le).trans (div_le_self (by positivity) ht1)⟩

omit [Fintype I] [Nonempty I] in
lemma LabelSize.pos (h : LabelSize v b) (i : I) : 0 < v i :=
  lt_of_lt_of_le (by positivity) (h.range i).1

lemma radius_formula (hv : ∀ i, 0 < v i) :
    radius v = 1/(3200 * Fintype.card I * (∑ i, v i)) := by
  have hm : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos (α:=I))
  have hf : 0 < ∑ i, v i := sum_pos (fun i _ => hv i) univ_nonempty
  unfold radius
  dsimp only
  rw [min_eq_left]
  · have hn : (0:ℝ) < Fintype.card I := by linarith
    field_simp
    ring
  · rw [mul_one_div]
    exact div_le_self (by positivity) (by linarith)

lemma radius_comparison (h : LabelSize v b) (ha : 1 / (2:ℝ)^b ≤ a) :
    outerRadius (Fintype.card I) a ≤ (2:ℝ)^(radiusBits (Fintype.card I) b) * radius v := by
  have hm : (0:ℝ) < Fintype.card I := by exact_mod_cast (Fintype.card_pos (α:=I))
  have hf : 0 < ∑ i, v i := sum_pos (fun i _ => h.pos i) univ_nonempty
  have s : (∑ i, v i) ≤ Fintype.card I * (2:ℝ)^b := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) fun i _ => (h.range i).2)
  have w : (Fintype.card I:ℝ) ≤ 2^(Fintype.card I) := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=Fintype.card I)).le
  have u : 6400 * (Fintype.card I:ℝ)^3 * ((2:ℝ)^b)^2 ≤
      (2:ℝ)^radiusBits (Fintype.card I) b := by
    unfold radiusBits
    rw [pow_add,pow_add,mul_comm 3,mul_comm 2 b,pow_mul,pow_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by norm_num) (pow_le_pow_left₀ hm.le w 3) (by positivity) (by positivity))
      (by positivity)
  rw [outerRadius,radius_formula h.pos,mul_one_div]
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ha)
  rw [div_div_eq_mul_div,div_one,le_div_iff₀ (by positivity)]
  apply le_trans _ u
  linarith only [mul_le_mul_of_nonneg_left s
    (show 0 ≤ (Fintype.card I:ℝ)^2 * 2^b by positivity)]
/-- The Euclidean closed ball, written without a choice of enumeration of the rows. -/
def dualBall (z : DualSpace I) (r : ℝ) : Set (DualSpace I) :=
  {x | (∑ i, ((x.1 i - z.1 i)^2 + (x.2 i - z.2 i)^2)) ≤ r^2}

omit [Fintype V] in
lemma initial_ball (ha : 0 < a) (hv : ∀ i, a ≤ v i)
    (hall : ∃ E ∈ S, ∀ i, (A i ∩ E).Nonempty) :
    regionSet A v k S ⊆ dualBall 0 (outerRadius (Fintype.card I) a) := by
  intro x hx
  change Region A v k S x.1 x.2 at hx
  have bnd := region_bound ha hv hall hx
  have sq (j : I) : (x.1 j)^2 + (x.2 j)^2 ≤ (1/a)^2 + (1/a)^2 :=
    add_le_add (pow_le_pow_left₀ (hx.1 j) (bnd j).1 2) (pow_le_pow_left₀ (hx.2.1 j) (bnd j).2 2)
  have hm : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos (α:=I))
  change (∑ j, ((x.1 j - 0)^2 + (x.2 j - 0)^2)) ≤ (2*(Fintype.card I:ℝ)/a)^2
  simp only [sub_zero]
  apply le_trans (sum_le_sum (s := univ) fun j _ => sq j)
  rw [sum_const,card_univ,nsmul_eq_mul,div_pow,div_pow,one_pow,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

omit [Fintype V] [Nonempty I] in
lemma box_ball (hr : 0 ≤ radius v) (h : HasBox A v k S) :
    ∃ z : DualSpace I, dualBall z (radius v) ⊆ regionSet A v k S := by
  obtain ⟨p,q,hb⟩ := h
  refine ⟨(p,q),fun x hx => ?_⟩
  have bnd (j : I) : (x.1 j - p j)^2 + (x.2 j - q j)^2 ≤ (radius v)^2 := by
    exact (single_le_sum (f:=fun i => (x.1 i - p i)^2 + (x.2 i - q i)^2)
      (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ j)).trans hx
  apply hb x.1 x.2
  · intro i
    rw [← sq_le_sq₀ (abs_nonneg _) hr,sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (bnd i)
  · intro i
    rw [← sq_le_sq₀ (abs_nonneg _) hr,sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (bnd i)

lemma volume_decay {m : ℕ} (hm : 0 < m) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hscale : R ≤ 2^radiusBits m b * r) (w : ℕ → ℝ) (h0 : w 0 ≤ R^(2*m))
    (hstep : ∀ j < cutCount m b,
      w (j+1) ≤ Real.exp (-1/(4*(2*m:ℕ):ℝ)) * w j) :
    w (cutCount m b) < r^(2*m) := by
  let d := 2*m
  let c := -1/(4*(d:ℝ))
  have hd : 0 < d := by unfold d; omega
  have ind (j : ℕ) (hj : j ≤ cutCount m b) :
      w j ≤ Real.exp ((j:ℝ)*c) * R^d := by
    induction j with
    | zero => simpa [d] using h0
    | succ j ih =>
      apply (hstep j hj).trans
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ c,Real.exp_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le
  have hc : (cutCount m b:ℝ)*c = -((radiusBits m b:ℝ)*d+1) := by
    change ((4*d*(radiusBits m b*d+1):ℕ):ℝ)*c = _
    unfold c
    push_cast
    field_simp
  have ha : R^d ≤ Real.exp ((radiusBits m b:ℝ)*d) * r^d := by
    rw [mul_comm (radiusBits m b:ℝ),Real.exp_nat_mul,← mul_pow]
    refine pow_le_pow_left₀ hR (hscale.trans ?_) d
    apply mul_le_mul_of_nonneg_right _ hr.le
    have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa only [← Real.exp_nat_mul,mul_one] using
      (pow_le_pow_left₀ (by norm_num) ht (radiusBits m b))
  apply lt_of_le_of_lt (ind _ le_rfl)
  rw [hc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add]
  exact mul_lt_of_lt_one_left (pow_pos hr _) (Real.exp_lt_one_iff.mpr (by linarith))

/-- A finite certificate for §7, with volume measured in units of the
Euclidean unit ball. The last hypothesis states monotonicity for
balls contained in the final set. A round-step routine must separately
prove the containment, shrinkage and terminal bounds. -/
theorem volume_recovery (h : LabelSize v b) (ha : 1/(2:ℝ)^b ≤ a)
    (hv : ∀ i, a ≤ v i) (hk : 1 ≤ k)
    (hall : ∃ E ∈ S, ∀ i, (A i ∩ E).Nonempty)
    (K : ℕ → Set (DualSpace I)) (w : ℕ → ℝ)
    (hstart : K 0 = dualBall 0 (outerRadius (Fintype.card I) a))
    (keep : ∀ j < cutCount (Fintype.card I) b, ∀ x ∈ regionSet A v k S, x ∈ K j → x ∈ K (j+1))
    (h0 : w 0 ≤ outerRadius (Fintype.card I) a ^ (2*Fintype.card I))
    (shrink : ∀ j < cutCount (Fintype.card I) b, w (j+1) ≤
      Real.exp (-1/(4*(2*Fintype.card I:ℕ):ℝ)) * w j)
    (terminal : ∀ z r, 0 < r → dualBall z r ⊆ K (cutCount (Fintype.card I) b) →
      r^(2*Fintype.card I) ≤ w (cutCount (Fintype.card I) b)) : Traces A v (79*k) S := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hR : 0 ≤ outerRadius (Fintype.card I) a := by unfold outerRadius; positivity
  have hr := radius_pos h.pos
  have decay := volume_decay Fintype.card_pos hR hr (radius_comparison h ha) w h0 shrink
  apply recover h.pos hk hall
  intro big
  obtain ⟨z,hz⟩ := box_ball hr.le big
  have cover (j : ℕ) (hj : j ≤ cutCount (Fintype.card I) b) : regionSet A v k S ⊆ K j := by
    induction j with
    | zero => rw [hstart];exact initial_ball ha0 hv hall
    | succ j ih => exact fun x hx => keep j hj x hx (ih (by omega) hx)
  exact decay.not_ge (terminal z _ hr (hz.trans (cover _ le_rfl)))


/-- The ellipsoid procedure is required to enclose the central half at
each step, and to supply its volume bounds. The retained family, its
cardinality and its ability to fit the rows then follow. -/
theorem cut_recovery (h : LabelSize v b) (ha : 1/(2:ℝ)^b ≤ a)
    (hv : ∀ i, a ≤ v i) (hk : 1 ≤ k)
    (E₀ : Finset V) (hall : ∀ i, (A i ∩ E₀).Nonempty)
    (cuts : ℕ → Cut V I) (centers : ℕ → DualSpace I)
    (violate : ∀ j < cutCount (Fintype.card I) b, 0 < residual A v k (centers j) (cuts j))
    (K : ℕ → Set (DualSpace I)) (w : ℕ → ℝ)
    (hstart : K 0 = dualBall 0 (outerRadius (Fintype.card I) a))
    (half : ∀ j < cutCount (Fintype.card I) b, ∀ x ∈ K j,
      residual A v k x (cuts j) ≤ residual A v k (centers j) (cuts j) → x ∈ K (j+1))
    (h0 : w 0 ≤ outerRadius (Fintype.card I) a ^ (2*Fintype.card I))
    (shrink : ∀ j < cutCount (Fintype.card I) b, w (j+1) ≤
      Real.exp (-1/(4*(2*Fintype.card I:ℕ):ℝ)) * w j)
    (terminal : ∀ z r, 0 < r → dualBall z r ⊆ K (cutCount (Fintype.card I) b) →
      r^(2*Fintype.card I) ≤ w (cutCount (Fintype.card I) b)) :
    Traces A v (79*k) (retained E₀ cuts (cutCount (Fintype.card I) b)) := by
  refine volume_recovery h ha hv hk ⟨E₀, mem_insert_self .., hall⟩
    K w hstart ?_ h0 shrink terminal
  intro j hj x hx hx'
  exact half j hj x hx' ((retained_ok hj hx).trans (violate j hj).le)

end Cube.Fit
end
end
