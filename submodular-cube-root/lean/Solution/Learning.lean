import Solution.Coverage

/-! ## Probability -/
noncomputable section
open Finset
open scoped Classical
namespace Cube.Stat
variable {X I Y V : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]


structure Law (X : Type) [Fintype X] where
  p : X → ℝ
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

def bit (P : Prop) : ℝ := if P then 1 else 0
@[simp] lemma yes {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
@[simp] lemma no {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit,h]
lemma bit_nn (P) : 0 ≤ bit P := by unfold bit; split <;> norm_num
lemma bit_le (P) : bit P ≤ 1 := by unfold bit; split <;> norm_num
lemma bit_mono {P Q} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · rw [yes hp,yes (h hp)]
  · rw [no hp]; exact bit_nn _

namespace Law
def mean (μ : Law X) (g : X → ℝ) := ∑ x, μ.p x * g x
def mass (μ : Law X) (U : Finset X) := μ.mean fun x => bit (x ∈ U)
variable (μ : Law X)
lemma mono {g f : X → ℝ} (h : ∀ x, g x ≤ f x) : μ.mean g ≤ μ.mean f :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nn x)
lemma mono_pos {g f : X → ℝ} (h : ∀ x, 0 < μ.p x → g x ≤ f x) : μ.mean g ≤ μ.mean f := by
  apply sum_le_sum
  intro x _
  rcases (μ.nn x).eq_or_lt with e|e
  · simp [←e]
  · exact mul_le_mul_of_nonneg_left (h x e) e.le
@[simp] lemma const (a : ℝ) : μ.mean (fun _ => a) = a := by
  simp only [mean, ← sum_mul,μ.total,one_mul]
lemma scale (c : ℝ) (f : X → ℝ) : μ.mean (fun x => c * f x) = c * μ.mean f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm .. 
lemma add (f g : X → ℝ) : μ.mean (fun x => f x + g x) = μ.mean f + μ.mean g := by
  simp only [mean,mul_add,sum_add_distrib]
lemma sub (f g : X → ℝ) : μ.mean (fun x => f x - g x) = μ.mean f - μ.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]
lemma means (ν : Law Y) (f : X → Y → ℝ) :
    μ.mean (fun x => ν.mean (f x)) = ν.mean (fun y => μ.mean (fun x => f x y)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
omit [Fintype Y] in
lemma mean_sum (s : Finset Y) (f : X → Y → ℝ) :
    μ.mean (fun x => ∑ y ∈ s, f x y) = ∑ y ∈ s, μ.mean (fun x => f x y) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
lemma mass_nn (U) : 0 ≤ μ.mass U := sum_nonneg fun _ _ => mul_nonneg (μ.nn _) (bit_nn _)
lemma mass_le (U) : μ.mass U ≤ 1 :=
  (μ.mono (f := fun _ => 1) (fun _ => bit_le _)).trans (μ.const 1).le
lemma incl {U W} (h : U ⊆ W) : μ.mass U ≤ μ.mass W :=
  μ.mono fun _ => bit_mono fun hx => h hx
lemma find {g : X → ℝ} {c : ℝ} (h : μ.mean g < c) :
    ∃ x, 0 < μ.p x ∧ g x < c := by
  by_contra! hn
  exact h.not_ge ((μ.const c).ge.trans (μ.mono_pos hn))

def independent (ν : I → Law X) : Law (I → X) where
  p z := ∏ i, (ν i).p (z i)
  nn _ := prod_nonneg fun _ _ => (ν _).nn _
  total := by rw [← Fintype.prod_sum (fun i x => (ν i).p x)];simp [Law.total]

def iid (m : ℕ) : Law (Fin m → X) := independent fun _ => μ

lemma factor (ν : I → Law X) (g : I → X → ℝ) :
    (independent ν).mean (fun z => ∏ i, g i (z i)) = ∏ i, (ν i).mean (g i) := by
  simp only [mean,independent,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (ν i).p x * g i x)).symm

lemma power (m : ℕ) (g : X → ℝ) :
    (μ.iid m).mean (fun z => ∏ i, g (z i)) = μ.mean g ^ m := by
  simpa [iid] using factor (fun _ : Fin m => μ) (fun _ => g)

lemma factor_pos {ν : I → Law X} {z : I → X} (hz : 0 < (independent ν).p z)
    (i : I) : 0 < (ν i).p (z i) := by
  apply (ν i).nn _ |>.lt_of_ne
  intro e
  exact hz.ne' (prod_eq_zero (mem_univ i) e.symm)

end Law

/-- Number of hits of an event on a sample, as a real. -/
def count {m : ℕ} (z : Fin m → X) (U : Finset X) := ∑ j, bit (z j ∈ U)

lemma fixed_event (μ : Law X) (U : Finset X) {ε : ℝ} (h : ε/4 ≤ μ.mass U) (m : ℕ) :
    (μ.iid m).mean (fun z => bit (count z U ≤ m*ε/16)) ≤ Real.exp (-(m:ℝ)*ε/16) := by
  let g := fun x => Real.exp (- bit (x ∈ U))
  have hg : μ.mean g ≤ Real.exp (-(ε/8)) := by
    have s (x) : g x ≤ 1 - 1/2 * bit (x ∈ U) := by
      by_cases hx : x ∈ U
      · simp only [g,yes hx, Real.exp_neg]
        have hh : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        rw [← one_div]
        exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hh).trans (by norm_num)
      · simp [g,hx]
    have e := μ.mono s
    rw [Law.sub,Law.const,Law.scale] at e
    unfold Law.mass at h
    linarith [Real.add_one_le_exp (-(ε/8))]
  have point (z : Fin m → X) : bit (count z U ≤ m*ε/16) ≤
      Real.exp (m*ε/16) * ∏ j, g (z j) := by
    simp only [g,← Real.exp_sum,← Real.exp_add,sum_neg_distrib]
    by_cases hx : count z U ≤ m*ε/16
    · rw [yes hx]; unfold count at hx; exact Real.one_le_exp_iff.mpr (by linarith)
    · rw [no hx]; exact (Real.exp_pos _).le
  apply ((μ.iid m).mono point).trans
  rw [Law.scale,μ.power]
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (μ.nn x) (Real.exp_pos _).le) hg m)
      (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul,← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end Cube.Stat
end

/-! ## Bracket -/
noncomputable section
open Finset
open scoped Classical
namespace Cube.Stat
variable {X I Y V : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

variable [DecidableEq X]

abbrev Box (X : Type) := Finset X × Finset X

lemma union_mass (μ : Law X) (U W : Finset X) :
    μ.mass (U ∪ W) + μ.mass (U ∩ W) = μ.mass U + μ.mass W := by
  unfold Law.mass
  rw [← Law.add, ← Law.add]
  apply congrArg μ.mean
  funext x
  by_cases h : x ∈ U <;> by_cases e : x ∈ W <;> simp [bit,h,e]

def chain (D : Finset (Finset X)) := ∀ U ∈ D, ∀ W ∈ D, U ⊆ W ∨ W ⊆ U

lemma bracket_step (μ : Law X) (D : Finset (Finset X)) (hD : chain D)
    {d : ℝ} (hd : 0 < d) (L : Finset X) :
    ∃ b : ℕ → Box X, ∀ A ∈ D, ∃ j : ℕ,
      (b j).1 ⊆ L ∪ A ∧ L ∪ A ⊆ (b j).2 ∧
      μ.mass (b j).2 - μ.mass (b j).1 ≤ d ∧
      μ.mass L + d*j ≤ μ.mass (b j).1 := by
  let C := D.image (fun Z => L ∪ Z)
  let part := fun j : ℕ => C.filter fun W =>
    μ.mass L + d*j ≤ μ.mass W ∧ μ.mass W ≤ μ.mass L + d*j + d
  have hb (j : ℕ) : ∃ B : Box X, ∀ W ∈ part j, B.1 ⊆ W ∧ W ⊆ B.2 ∧
      μ.mass B.2 - μ.mass B.1 ≤ d ∧ μ.mass L + d*j ≤ μ.mass B.1 := by
    by_cases hj : (part j).Nonempty
    case neg => exact ⟨(∅,∅),fun W h => (hj ⟨W,h⟩).elim⟩
    obtain ⟨U,hu,hu'⟩ := (part j).exists_min_image Finset.card hj
    obtain ⟨V,hv,hv'⟩ := (part j).exists_max_image Finset.card hj
    have ord (P Q : Finset X) (hp : P ∈ part j) (hq : Q ∈ part j) (hh : P.card ≤ Q.card) :
        P ⊆ Q := by
      obtain ⟨p,hpp,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
      obtain ⟨q,hqq,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
      rcases hD p hpp q hqq with h|h
      · exact union_subset_union Subset.rfl h
      · exact (eq_of_subset_of_card_le (union_subset_union Subset.rfl h) hh).symm.subset
    have h1 := (mem_filter.mp hu).2.1
    have h2 := (mem_filter.mp hv).2.2
    exact ⟨(U,V),fun W hw => ⟨ord U W hu hw (hu' W hw), ord W V hw hv (hv' W hw),
      show μ.mass V - μ.mass U ≤ d by linarith, h1⟩⟩
  choose b hb' using hb
  refine ⟨b, fun A hA => ?_⟩
  let t := (μ.mass (L ∪ A) - μ.mass L) / d
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (μ.incl subset_union_left)) hd.le
  refine ⟨⌊t⌋₊,hb' _ _ (mem_filter.mpr ⟨mem_image_of_mem _ hA,?_,?_⟩)⟩
  · linarith [(le_div_iff₀ hd).mp (Nat.floor_le ht)]
  · linarith [(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one t)]

omit [Fintype V] in
/-- Count increments relative to the already covered population. This avoids
    an extra log n from separately rounding n thresholds. -/
lemma bracket_code (μ : Law X) (D : V → Finset (Finset X)) (hD : ∀ i, chain (D i))
    {d : ℝ} (hd : 0 < d) (s : Finset V) :
    ∃ dec : (V → ℕ) → Box X, ∀ A : V → Finset X, (∀ i, A i ∈ D i) →
      ∃ k : V → ℕ, d * (∑ i ∈ s, (k i : ℝ)) ≤ μ.mass (dec k).1 ∧
        ∀ z, (∀ i ∈ s, z i = k i) → dec z = dec k ∧
        (dec z).1 ⊆ s.biUnion A ∧ s.biUnion A ⊆ (dec z).2 ∧
        μ.mass (dec z).2 - μ.mass (dec z).1 ≤ s.card * d := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => (∅,∅),fun _ _ => ⟨fun _ => 0,?_,?_⟩⟩
    · simpa using μ.mass_nn ∅
    · simp
  | @insert i s hi ih =>
    obtain ⟨dec,hdec⟩ := ih
    choose b hb using bracket_step μ (D i) (hD i) hd
    let step := fun (p : Box X) (j : ℕ) => ((b p.1 j).1, p.2 ∪ (b p.1 j).2)
    refine ⟨fun z => step (dec z) (z i),fun A hA => ?_⟩
    obtain ⟨k,hk,hz⟩ := hdec A hA
    obtain ⟨_,hl,hr,he⟩ := hz k (fun _ _ => rfl)
    obtain ⟨j,h1,h2,h3,h4⟩ := hb (dec k).1 (A i) (hA i)
    let u := Function.update k i j
    have ui : u i = j := by simp [u]
    have us (v) (hv : v ∈ s) : u v = k v := Function.update_of_ne (by rintro rfl; contradiction) ..
    have du := (hz u us).1
    refine ⟨u,?_,?_⟩
    · dsimp only
      rw [sum_insert hi, sum_congr (s₂ := s) rfl
        (show ∀ v ∈ s, (u v : ℝ) = k v from fun v hv => by rw [us v hv]), du,ui]
      change _ ≤ μ.mass (b (dec k).1 j).1
      linarith
    intro z h
    have dz := (hz z fun v hv => (h v (mem_insert_of_mem hv)).trans (us v hv)).1
    dsimp only
    rw [dz, du, h i (mem_insert_self ..),ui,biUnion_insert]
    dsimp [step]
    refine ⟨rfl, h1.trans ((union_subset_union hl Subset.rfl).trans (union_comm _ _).subset),
      union_subset ((subset_union_right.trans h2).trans subset_union_right)
        (hr.trans subset_union_left), ?_⟩
    have e := μ.incl (show (dec k).1 ⊆ (dec k).2 ∩ (b (dec k).1 j).2 from
      subset_inter (hl.trans hr) (subset_union_left.trans h2))
    push_cast [card_insert_of_notMem hi]
    linarith [union_mass μ (dec k).2 (b (dec k).1 j).2]

end Cube.Stat
end

/-! ## Entropy -/
noncomputable section
open Finset
open scoped Classical
namespace Cube.Stat
variable {X I Y V : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

variable [DecidableEq X]

def width (n d : ℝ) := Real.exp 1 * (1 + 1/(n*d))

lemma geometric (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ j : Fin N, Real.exp (-t * (j.val : ℝ)) ≤ 1 + 1/t := by
  let g := fun i : ℕ => Real.exp (-t * i)
  have e : (∑ j : Fin N, Real.exp (-t * (j.val : ℝ))) = ∑ j ∈ range N, g j :=
    Fin.sum_univ_eq_sum_range g N
  rw [e]
  have aux (j : ℕ) : g j ≤ (1+1/t) * (g j - g (j+1)) := by
    have he : g (j+1) * Real.exp t = g j := by
      unfold g; rw [← Real.exp_add]; push_cast; congr 1;ring
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (show 0 ≤ g (j+1) from (Real.exp_pos _).le)
    rw [he] at hh
    field_simp
    linarith
  apply (sum_le_sum fun j (_ : j ∈ range N) => aux j).trans
  rw [← mul_sum,sum_range_sub']
  apply mul_le_of_le_one_right (by positivity)
  simpa [g] using (Real.exp_pos (-t * (N : ℝ))).le

lemma codes (V : Type) [Fintype V] [DecidableEq V] {d : ℝ} (hd : 0 < d)
    (hn : 0 < Fintype.card V) :
    ∃ C : Finset (V → ℕ), (C.card : ℝ) ≤ width (Fintype.card V) d ^ Fintype.card V ∧
      ∀ k : V → ℕ, d * (∑ i, (k i : ℝ)) ≤ 1 → k ∈ C := by
  let N := ⌊1/d⌋₊ + 1
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := by unfold n; exact_mod_cast hn
  let S := univ.filter (fun z : V → Fin N => d * (∑ i, ((z i).val : ℝ)) ≤ 1)
  let r := fun j : Fin N => Real.exp (-(n*d) * (j.val : ℝ))
  let ψ := fun z : V → Fin N => fun i => (z i).val
  refine ⟨S.image ψ,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr (card_image_le (s := S) (f := ψ)))
    have e : (S.card : ℝ) = ∑ _z ∈ S, (1:ℝ) := by simp
    rw [e]
    have aux (z) (hz : z ∈ S) : 1 ≤ Real.exp n * ∏ i, r (z i) := by
      have h := (mem_filter.mp hz).2
      simp only [r,← Real.exp_sum,← Real.exp_add,← mul_sum]
      apply Real.one_le_exp_iff.mpr
      linarith [mul_le_mul_of_nonneg_left h hn'.le]
    apply (sum_le_sum aux).trans
    rw [← mul_sum]
    have hsub : (∑ z ∈ S, ∏ i, r (z i)) ≤ ∑ z : V → Fin N, ∏ i, r (z i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => (Real.exp_pos _).le
    apply (mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le).trans
    rw [← Fintype.prod_sum (fun (_ : V) j => r j),prod_const,card_univ]
    unfold width
    rw [mul_pow,← Real.exp_nat_mul,mul_one]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (geometric N (mul_pos hn' hd)) _) (Real.exp_pos _).le
  · intro k hk
    have h (i : V) : k i < N := by
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [le_div_iff₀ hd,mul_comm]
      exact (mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => (k i : ℝ))
        (fun _ _ => by positivity) (mem_univ i)) hd.le).trans hk
    exact mem_image.mpr ⟨fun i => ⟨k i,h i⟩,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩

theorem brackets (μ : Law X) (D : V → Finset (Finset X)) (hD : ∀ i, chain (D i))
    (hn : 0 < Fintype.card V) {d : ℝ} (hd : 0 < d) :
    ∃ B : Finset (Box X), (B.card : ℝ) ≤ width (Fintype.card V) d ^ Fintype.card V ∧
      ∀ A : V → Finset X, (∀ i, A i ∈ D i) →
      ∃ b ∈ B, b.1 ⊆ univ.biUnion A ∧ univ.biUnion A ⊆ b.2 ∧
        μ.mass b.2 - μ.mass b.1 ≤ Fintype.card V * d := by
  obtain ⟨dec,h⟩ := bracket_code μ D hD hd univ
  obtain ⟨C,hc,hk⟩ := codes V hd hn
  refine ⟨C.image dec, (Nat.cast_le.mpr card_image_le).trans hc, fun A hA => ?_⟩
  obtain ⟨k,hm,hh⟩ := h A hA
  exact ⟨dec k, mem_image_of_mem _ (hk k (hm.trans (μ.mass_le _))),
    by simpa using (hh k (fun _ _ => rfl)).2⟩

end Cube.Stat
end

/-! ## Majority -/
noncomputable section
open Finset
open scoped Classical
namespace Cube.Stat
variable {X I Y V : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]


variable [DecidableEq X]
variable {m a : ℕ} {ε : ℝ}
def rounds (ε : ℝ) (a : ℕ) := 1000 * Real.log (200 / ε) ≤ (a:ℝ)

theorem amplify (ν : Law Y) (r : Y → ℝ) (hr : ∀ y, r y = 0 ∨ r y = 1)
    (hl : ν.mean r ≤ 47/100) (he : 0 < ε) (ha : rounds ε a) :
    (ν.iid a).mean (fun z => bit ((a:ℝ) ≤ 2 * ∑ i, r (z i))) ≤ ε / 200 := by
  let t := Real.log (53/50)
  let g := fun y => Real.exp (t * (2 * r y - 1))
  have bound : ν.mean g ≤ Real.exp (-(1/1000)) := by
    have e (y) : g y = 50/53 + (53/50 - 50/53)*r y := by
      have h : Real.exp t = 53/50 := Real.exp_log (by norm_num)
      unfold g
      rcases hr y with h'|h'
      · rw [h']; ring_nf; rw [Real.exp_neg,h]; norm_num
      · rw [h']; ring_nf; rw [h]
    rw [show g = fun y => 50/53 + (53/50-50/53)*r y from funext e]
    rw [Law.add,Law.const,Law.scale]
    linarith [Real.add_one_le_exp (-(1/1000))]
  have point (z : Fin a → Y) : bit ((a:ℝ) ≤ 2 * ∑ i, r (z i)) ≤ ∏ i, g (z i) := by
    simp only [g,← Real.exp_sum,← mul_sum, sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
    by_cases hz : (a:ℝ) ≤ 2 * ∑ i, r (z i)
    · rw [yes hz]
      exact Real.one_le_exp_iff.mpr (mul_nonneg (Real.log_pos (by norm_num : (1:ℝ) < 53/50)).le
        (sub_nonneg.mpr hz))
    · rw [no hz]; exact (Real.exp_pos _).le
  apply ((ν.iid a).mono point).trans
  rw [ν.power]
  have gn : 0 ≤ ν.mean g := sum_nonneg fun _ _ => mul_nonneg (ν.nn _) (Real.exp_pos _).le
  apply (pow_le_pow_left₀ gn bound a).trans
  rw [← Real.exp_nat_mul]
  apply le_trans (Real.exp_le_exp.mpr (show (a:ℝ) * -(1/1000) ≤ -Real.log (200/ε) by
    unfold rounds at ha; linarith))
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

def vote (U : Fin a → Finset X) :=
  univ.filter fun x => (a:ℝ) ≤ 2 * ∑ j, bit (x ∈ U j)

omit [DecidableEq X] in
lemma vote_bit (U : Fin a → Finset X) (x) :
    bit (x ∈ vote U) = bit ((a:ℝ) ≤ 2 * ∑ j, bit (x ∈ U j)) := by simp [vote]

set_option maxHeartbeats 900000 in
/-- Extract one array of tests that misses little true bad mass and marks
    few training rows. The law of the array is used only in this existence proof. -/
theorem select_vote (μ : Law X) (z : Fin m → X) (H : Finset X)
    (ν : Law Y) (U : Y → Finset X) (he : 0 < ε) (ha : rounds ε a) (hm : 0 < m)
    (lo : ∀ j, ν.mean (fun y => bit (z j ∈ U y)) ≤ 47/100)
    (hi : ∀ x ∈ H, ν.mean (fun y => bit (x ∉ U y)) ≤ 47/100) :
    ∃ w : Fin a → Y, 0 < (ν.iid a).p w ∧ count z (vote (U ∘ w)) ≤ m*ε/16 ∧
      μ.mass H - ε/16 ≤ μ.mass (vote (U ∘ w)) := by
  let D := ν.iid a
  let R := fun w : Fin a → Y => vote (U ∘ w)
  have sam : D.mean (fun w => count z (R w)) ≤ m*(ε/200) := by
    unfold count
    rw [Law.mean_sum]
    apply le_trans (b := ∑ _j : Fin m, ε/200)
    · apply sum_le_sum
      intro j _
      simp only [R,vote_bit,Function.comp_apply]
      exact amplify ν (fun y => bit (z j ∈ U y)) (fun y => by unfold bit; split <;> simp) (lo j) he ha
    · simp
  -- Use the actual missed mass so both costs are nonnegative.
  have miss : D.mean (fun w => μ.mass (H \ R w)) ≤ ε/200 := by
    unfold Law.mass
    rw [Law.means]
    apply le_trans _ (μ.const (ε/200)).le
    apply μ.mono
    intro x
    by_cases hx : x ∈ H
    · apply le_trans _ (amplify ν (fun y => bit (x ∉ U y)) (fun y => by unfold bit; split <;> simp) (hi x hx) he ha)
      apply D.mono
      intro w
      apply bit_mono
      intro hw
      have nw := (mem_sdiff.mp hw).2
      have e : (∑ i, bit (x ∉ U (w i))) = (a:ℝ) - ∑ i, bit (x ∈ U (w i)) := by
        have h (i) : bit (x ∉ U (w i)) = 1 - bit (x ∈ U (w i)) := by
          by_cases h : x ∈ U (w i) <;> simp [bit,h]
        simp [h,sum_sub_distrib]
      simp only [R,vote,mem_filter,mem_univ,true_and,Function.comp_apply,not_le] at nw
      linarith
    · simpa [hx,bit] using (show 0 ≤ ε/200 by positivity)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have both : D.mean (fun w => count z (R w) + m * μ.mass (H \ R w)) < m * ε/16 := by
    rw [Law.add,Law.scale]
    linarith [mul_le_mul_of_nonneg_left miss hm'.le,mul_pos hm' he]
  obtain ⟨w,hw,h⟩ := D.find both
  refine ⟨w,hw,?_,?_⟩
  · change count z (R w) ≤ _
    linarith [mul_nonneg hm'.le (μ.mass_nn (H \ R w))]
  · have c : 0 ≤ count z (R w) := sum_nonneg fun _ _ => bit_nn _
    have r : μ.mass (H \ R w) ≤ ε/16 := by apply le_of_mul_le_mul_left _ hm'; linarith
    have q : μ.mass H ≤ μ.mass (H \ R w) + μ.mass (R w) := by
      unfold Law.mass
      rw [← Law.add]
      apply μ.mono
      intro x
      by_cases h : x ∈ R w <;> by_cases g : x ∈ H <;> simp [bit,h,g]
    change _ ≤ μ.mass (R w)
    linarith
end Cube.Stat
end

/-! ## Clocks -/
noncomputable section
open Finset
open scoped Classical
namespace Cube.Stat
variable {X I Y V : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

variable [DecidableEq X]

def upper (r : X → ℝ) (A : Finset X) := ∀ x ∈ A, ∀ y, r x ≤ r y → y ∈ A

/-- Finite inverse transform sampling. Only the finitely many required
    comparisons of an exponential clock are generated. -/
lemma layer_law (r : X → ℝ) (hr : ∀ x, 0 ≤ r x) (hs : ∀ x, r x ≤ 1) :
    ∃ ν : Law (Finset X), (∀ A, 0 < ν.p A → upper r A) ∧
      ∀ x, ν.mean (fun A => bit (x ∈ A)) = r x := by
  suffices aux : ∀ S : Finset X, ∀ (u : X → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x, 0 ≤ u x) → (∀ x, u x ≤ M) → (∀ x, 0 < u x → x ∈ S) →
      (∀ x y, r x ≤ r y → u x ≤ u y) →
      ∃ p : Finset X → ℝ, (∀ A, 0 ≤ p A) ∧ (∑ A, p A) = M ∧
      (∀ A, 0 < p A → upper r A) ∧ ∀ x, (∑ A, p A * bit (x ∈ A)) = u x by
    obtain ⟨p,hp,ht,hu,hx⟩ := aux univ r 1 zero_le_one hr hs (fun _ _ => mem_univ _) (fun _ _ h => h)
    exact ⟨⟨p,hp,ht⟩, hu,hx⟩
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  ·
    intro u M hm hn hb hS hmono
    let B := univ.filter fun x => 0 < u x
    by_cases he : B.Nonempty
    case neg =>
      have hz (x) : u x = 0 := le_antisymm (le_of_not_gt fun g =>
        he ⟨x, mem_filter.mpr ⟨mem_univ _,g⟩⟩) (hn x)
      refine ⟨fun A => if A = ∅ then M else 0, fun A => by dsimp only; split; exact hm; exact le_rfl,
        by simp, ?_, ?_⟩
      · intro A h
        dsimp only at h
        split at h
        · subst A; simp [upper]
        · exact (lt_irrefl _ h).elim
      · intro x; simp [ite_mul,hz]
    obtain ⟨i,hi,hmin⟩ := B.exists_min_image u he
    have hi' : 0 < u i := (mem_filter.mp hi).2
    let v := fun x => max (u x - u i) 0
    have hc (x) : v x ≤ M - u i := max_le (sub_le_sub (hb x) le_rfl) (sub_nonneg.mpr (hb i))
    have hsup (x) (hx : 0 < v x) : x ∈ S.erase i := by
      have h' : u i < u x := by unfold v at hx; grind
      exact mem_erase.mpr ⟨by rintro rfl; exact lt_irrefl _ h',hS x (hi'.trans h')⟩
    obtain ⟨p,hp,ht,hu,hx⟩ := ih (S.erase i) (erase_ssubset (hS i hi')) v (M-u i)
      (sub_nonneg.mpr (hb i)) (fun _ => le_max_right _ _) hc hsup
      (fun x y e => max_le_max (sub_le_sub (hmono x y e) le_rfl) le_rfl)
    refine ⟨fun A => p A + if A = B then u i else 0, fun A => add_nonneg (hp A)
      (by split; exact hi'.le;exact le_rfl), ?_, ?_, ?_⟩
    · simp [sum_add_distrib,ht]
    · intro A h
      by_cases a : A = B
      · subst A
        intro x hx y hy
        exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 (hmono x y hy)⟩
      · exact hu A (by simpa [a] using h)
    · intro x
      simp only [add_mul,sum_add_distrib,hx,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
      by_cases h : x ∈ B
      · unfold v; rw [yes h,max_eq_left (sub_nonneg.mpr (hmin x h))];ring
      · have hz := le_antisymm (le_of_not_gt fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)) (hn x)
        simp [v,h,hz,hi'.le]

abbrev Rows (V : Type) := Finset (Finset V)
abbrev Draw (V : Type) := Finset V → Rows V

def axes (f : Finset V → ℝ) (i : V) :=
  univ.filter fun U : Rows V => (∀ A ∈ U, i ∈ A) ∧
    ∀ A ∈ U, ∀ B : Finset V, i ∈ B → f B ≤ f A → B ∈ U

lemma axes_chain (f : Finset V → ℝ) (i : V) : chain (axes f i) := by
  intro U hu W hw
  obtain ⟨u,u'⟩ := (mem_filter.mp hu).2
  obtain ⟨w,w'⟩ := (mem_filter.mp hw).2
  by_cases h : U ⊆ W
  · exact Or.inl h
  obtain ⟨A,ha,hn⟩ := not_subset.mp h
  right
  intro B hb
  rcases le_total (f B) (f A) with e|e
  · exact u' A ha B (w B hb) e
  · exact (hn (w' B hb A (u A ha) e)).elim

def rings (z : Draw V) : Rows V :=
  univ.filter fun A => ∃ E, A ∈ z E ∧ (A ∩ E).Nonempty

lemma rings_axes {f : Finset V → ℝ} {z : Draw V}
    (h : ∀ E, ∀ A ∈ z E, ∀ B, f B ≤ f A → B ∈ z E) :
    ∃ U : V → Rows V, (∀ i, U i ∈ axes f i) ∧ univ.biUnion U = rings z := by
  let U := fun i => univ.filter fun A : Finset V => i ∈ A ∧ ∃ E : Finset V, i ∈ E ∧ A ∈ z E
  refine ⟨U, fun i => mem_filter.mpr ⟨mem_univ _,?_,?_⟩, ?_⟩
  · exact fun A ha => (mem_filter.mp ha).2.1
  · intro A ha B hi hb
    obtain ⟨E,he,hia⟩ := (mem_filter.mp ha).2.2
    exact mem_filter.mpr ⟨mem_univ _,hi,E,he,h E A hia B hb⟩
  · ext A
    simp only [U,rings,mem_biUnion,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,E,he,ha⟩
      exact ⟨E,ha,i,mem_inter.mpr ⟨hi,he⟩⟩
    · rintro ⟨E,ha,i,hi⟩
      exact ⟨i,(mem_inter.mp hi).1,E,(mem_inter.mp hi).2,ha⟩

end Cube.Stat
end

/-! ## ClockLaw -/
noncomputable section
open Finset
open scoped Classical
namespace Cube.Stat
variable {X I Y V : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

open Cube

theorem clock_law {w f b : Finset V → ℝ} (hw : ∀ E, 0 ≤ w E)
    (hb : ∀ A, 0 ≤ b A) (hm : ∀ A B, f B ≤ f A → b A ≤ b B) :
    ∃ ν : Law (Draw V),
      (∀ z, 0 < ν.p z → ∃ U : V → Rows V, (∀ i, U i ∈ axes f i) ∧ univ.biUnion U = rings z) ∧
      ∀ A, ν.mean (fun z => bit (A ∉ rings z)) = Real.exp (-(b A * coverage w A)) := by
  let u := fun E A => 1 - Real.exp (-(b A * w E))
  have pos (E A) : 0 ≤ u E A := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hb A) (hw E))))
  have cap (E A) : u E A ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  choose laws hu hx using fun E => layer_law (u E) (pos E) (cap E)
  refine ⟨Law.independent laws,fun z hz => rings_axes (fun E A ha B h =>
    hu E _ (Law.factor_pos hz E) A ha B ?_),?_⟩
  · exact sub_le_sub le_rfl (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (hm A B h) (hw E))))
  intro A
  let g := fun (E : Finset V) (R : Rows V) =>
    if (A ∩ E).Nonempty then 1 - bit (A ∈ R) else 1
  have miss (z : Draw V) : bit (A ∉ rings z) = ∏ E, g E (z E) := by
    by_cases h : A ∈ rings z
    · obtain ⟨E,h1,h2⟩ := (mem_filter.mp h).2
      rw [no (not_not.mpr h)]
      exact (prod_eq_zero (mem_univ E) (show g E (z E) = 0 by simp [g,h1,h2])).symm
    · rw [yes h]
      symm
      apply prod_eq_one
      intro E _
      unfold g
      split
      · rename_i he
        have hn : A ∉ z E := fun ha => h (mem_filter.mpr ⟨mem_univ _,E,ha,he⟩)
        simp [hn]
      · rfl
  have mean (E : Finset V) : (laws E).mean (g E) = Real.exp (-(b A * (w E * hit E A))) := by
    by_cases h : (A ∩ E).Nonempty
    · have e : g E = fun R => 1 - bit (A ∈ R) := by funext; simp [g,h]
      rw [e,Law.sub,Law.const,hx]
      simp [u,hit,h]
    · have e : g E = fun _ => 1 := by funext; simp [g,h]
      simp [e,hit,h]
  simp_rw [miss]
  rw [Law.factor]
  simp only [mean,coverage,mul_sum,← Real.exp_sum,sum_neg_distrib]

lemma small_exp {u : ℝ} (h : u ≤ 5/8) : 53/100 ≤ Real.exp (-u) := by
  apply le_trans _ (Real.exp_le_exp.mpr (neg_le_neg h))
  have a := Real.add_one_le_exp (-(5/8)/32)
  have e : -(5/8 : ℝ) = (32:ℕ) * (-(5/8)/32 : ℝ) := by norm_num
  rw [e,Real.exp_nat_mul]
  exact le_trans (by norm_num : (53:ℝ)/100 ≤ (-(5/8)/32 + 1 : ℝ)^32)
    (pow_le_pow_left₀ (by norm_num) a 32)

lemma large_exp {u : ℝ} (h : 19/25 ≤ u) : Real.exp (-u) ≤ 47/100 := by
  apply (Real.exp_le_exp.mpr (neg_le_neg h)).trans
  rw [Real.exp_neg, ← one_div,div_le_iff₀ (Real.exp_pos _)]
  have a := Real.add_one_le_exp ((19/25)/128)
  have e : (19/25 : ℝ) = (128:ℕ) * ((19/25)/128 : ℝ) := by norm_num
  rw [e,Real.exp_nat_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) a 128)
    (by norm_num : (0:ℝ) ≤ 47/100))
  norm_num

end Cube.Stat
end

/-! ## Estimates -/
noncomputable section
open Finset
open scoped Classical
namespace Cube.Stat
variable {X I Y V : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

variable [DecidableEq X] {m a : ℕ} {ε : ℝ}

def event (P : X → Prop) : Finset X := univ.filter P
omit [DecidableEq X] in
@[simp] lemma mem_event (P : X → Prop) (x : X) : x ∈ event P ↔ P x := by simp [event]

lemma approx_vote (μ : Law X) (U W : Fin a → Finset X) (h : ∀ i, W i ⊆ U i)
    {δ : ℝ} (hd : ∀ i, μ.mass (U i) - μ.mass (W i) ≤ δ) :
    vote W ⊆ vote U ∧ μ.mass (vote U) - μ.mass (vote W) ≤ (a:ℝ)*δ := by
  have mono {P Q : Fin a → Finset X} (x : X) (e : ∀ i, x ∈ P i → x ∈ Q i)
      (hx : x ∈ vote P) : x ∈ vote Q := by
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => bit_mono (e i)) (by norm_num)
  refine ⟨fun _ hx => mono _ (fun i hh => h i hh) hx,?_⟩
  have point (x) : bit (x ∈ vote U) - bit (x ∈ vote W) ≤
      ∑ i, (bit (x ∈ U i) - bit (x ∈ W i)) := by
    have nn (i) : 0 ≤ bit (x ∈ U i) - bit (x ∈ W i) :=
      sub_nonneg.mpr (bit_mono fun hi => h i hi)
    by_cases e : ∀ i, x ∈ U i → x ∈ W i
    · exact (sub_nonpos.mpr (bit_mono (mono x e))).trans (sum_nonneg fun i _ => nn i)
    push Not at e
    obtain ⟨i,hi,hn⟩ := e
    apply le_trans _ (single_le_sum (f := fun i => bit (x ∈ U i) - bit (x ∈ W i))
      (fun i _ => nn i) (mem_univ i))
    rw [yes hi,no hn]
    exact sub_le_sub (bit_le _) (bit_nn _)
  have he := μ.mono point
  rw [Law.sub, Law.mean_sum] at he
  apply he.trans
  apply le_trans (b := ∑ _i : Fin a, δ)
  · exact sum_le_sum fun i _ => by rw [Law.sub];exact hd i
  · simp

def Alarm (μ : Law X) (B : Finset (Finset X)) (a : ℕ) (ε : ℝ) (z : Fin m → X) :=
  ∃ W : Fin a → Finset X, (∀ i, W i ∈ B) ∧ ε/4 ≤ μ.mass (vote W) ∧ count z (vote W) ≤ m*ε/16

omit [DecidableEq X] in
lemma alarm_bound (μ : Law X) (B : Finset (Finset X)) (a m : ℕ) (ε : ℝ) :
    (μ.iid m).mean (fun z => bit (Alarm μ B a ε z)) ≤
    B.card ^ a * Real.exp (-(m:ℝ)*ε/16) := by
  let F := fun w : Fin a → ↥B => vote (fun i => (w i).val)
  let g := fun (z : Fin m → X) (w : Fin a → ↥B) =>
    bit (ε/4 ≤ μ.mass (F w) ∧ count z (F w) ≤ m*ε/16)
  have point (z : Fin m → X) : bit (Alarm μ B a ε z) ≤ ∑ w, g z w := by
    by_cases h : Alarm μ B a ε z
    · rw [yes h]
      obtain ⟨W,hw,h1,h2⟩ := h
      let w : Fin a → ↥B := fun i => ⟨W i, hw i⟩
      apply le_trans _ (single_le_sum (f := g z) (fun _ _ => bit_nn _) (mem_univ w))
      exact (yes (show ε/4 ≤ μ.mass (F w) ∧ count z (F w) ≤ m*ε/16 from ⟨h1,h2⟩)).ge
    · rw [no h]; exact sum_nonneg fun _ _ => bit_nn _
  apply ((μ.iid m).mono point).trans
  rw [Law.mean_sum]
  apply le_trans (b := ∑ _w : Fin a → ↥B, Real.exp (-(m:ℝ)*ε/16))
  · apply sum_le_sum
    intro w _
    by_cases e : ε/4 ≤ μ.mass (F w)
    · simpa [g,e] using fixed_event μ (F w) e m
    · simp [g,e,bit,(Real.exp_pos _).le]
  · simp

theorem alarm_of_excess (μ : Law X) (B : Finset (Finset X)) (z : Fin m → X)
    (H : Finset X) (hH : ε/2 < μ.mass H) (ν : Law Y) (U : Y → Finset X)
    (he : 0 < ε) (ha : rounds ε a) (hm : 0 < m)
    (lo : ∀ j, ν.mean (fun y => bit (z j ∈ U y)) ≤ 47/100)
    (hi : ∀ x ∈ H, ν.mean (fun y => bit (x ∉ U y)) ≤ 47/100)
    {δ : ℝ} (hd : (a:ℝ)*δ ≤ ε/16)
    (cover : ∀ y, 0 < ν.p y → ∃ W ∈ B, W ⊆ U y ∧ μ.mass (U y) - μ.mass W ≤ δ) :
    Alarm μ B a ε z := by
  obtain ⟨w,hw,h₁,h₂⟩ := select_vote μ z H ν U he ha hm lo hi
  choose W hW hW' hW'' using fun i => cover (w i) (Law.factor_pos (ν := fun _ : Fin a => ν) hw i)
  obtain ⟨inc,e⟩ := approx_vote μ (U ∘ w) W hW' hW''
  refine ⟨W,hW,by linarith,?_⟩
  exact le_trans (sum_le_sum fun i _ => bit_mono fun hi => inc hi) h₁

end Cube.Stat
end

/-! ## Threshold -/
noncomputable section
open Finset
open scoped Classical
namespace Cube.Stat
variable {X I Y V : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

variable {m a : ℕ} {ε η n : ℝ}

def samples (n ε η : ℝ) (a : ℕ) :=
  20/ε * (2*n*a*Real.log (200*Real.exp 1*a/ε) + Real.log (2/η))

lemma threshold (N : ℕ) (hn : 0 < N) (he : 0 < ε) (he' : ε < 1)
    (hu : 0 < η) (hu' : η < 1) (ha : 0 < a) (hm : samples N ε η a ≤ m) :
    2 * ((width N (ε/(16*a*N)) ^ N)^a * Real.exp (-(m:ℝ)*ε/16)) ≤ η := by
  have an : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have nn : 0 < (N:ℝ) := by exact_mod_cast hn
  have ap : 0 < (a:ℝ) := by positivity
  let R := 200 * Real.exp 1 * a / ε
  have wb : width N (ε/(16*a*N)) ≤ R := by
    unfold width R
    have h : 1 / ((N:ℝ) * (ε / (16*a*N))) = 16*a/ε := by field_simp
    rw [h]
    field_simp
    linarith
  have rp : 1 < R := by
    apply lt_of_lt_of_le _ wb
    unfold width
    exact one_lt_mul_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos)
      (le_add_of_nonneg_right (by positivity))
  have hlog := Real.log_pos rp
  have hl := Real.log_pos (show 1 < 2/η by rw [lt_div_iff₀ hu];linarith)
  have e : (2*(N:ℝ)*a*Real.log R + Real.log (2/η))*20 ≤ m*ε := by
    unfold samples at hm
    rwa [div_mul_eq_mul_div, div_le_iff₀ he, mul_comm 20] at hm
  have z : (a:ℝ) * (N * Real.log R) + -(m:ℝ)*ε/16 ≤ - Real.log (2/η) := by
    linarith [mul_pos ap (mul_pos nn hlog)]
  apply le_trans (b := 2 * ((R ^ N)^a * Real.exp (-(m:ℝ)*ε/16)))
  · have h0 : 0 ≤ width N (ε/(16*a*N)) := by unfold width; positivity
    gcongr
  have eh : R ^ N = Real.exp (N * Real.log R) := by
    rw [Real.exp_nat_mul,Real.exp_log (by linarith)]
  rw [eh,← Real.exp_nat_mul,← Real.exp_add]
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr z) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [Real.exp_neg,Real.exp_log (by positivity),inv_div]
  linarith
end Cube.Stat
end

/-! ## Transfer -/
noncomputable section
open Finset
open scoped Classical
namespace Cube.Stat
variable {X I Y V : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

variable {m a : ℕ} {ε k δ : ℝ} {f w : Finset V → ℝ}
def fits (f : Finset V → ℝ) (k : ℝ) (z : Fin m → Finset V) (w : Finset V → ℝ) :=
  (∀ E, 0 ≤ w E) ∧ ∀ j, f (z j) ≤ coverage w (z j) ∧ coverage w (z j) ≤ 81*k*f (z j)

def cut (f : Finset V → ℝ) (C : Rows V) := event fun A => 0 < f A ∧ A ∉ C
def outside (f g : Finset V → ℝ) (k : ℝ) :=
  event fun A => ¬(g A ≤ f A ∧ f A ≤ 121*k*g A)
def predict (w : Finset V → ℝ) (k : ℝ) (A) := coverage w A / (99*k)

lemma floor_pos (u : X → ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ x, 0 < u x → c ≤ u x := by
  let U := univ.filter fun x => 0 < u x
  by_cases h : U.Nonempty
  · obtain ⟨i,hi,he⟩ := U.exists_min_image u h
    exact ⟨u i, (mem_filter.mp hi).2, fun x hx => he _ (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩
  · exact ⟨1,one_pos,fun x hx => (h ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩).elim⟩

def Book (μ : Law (Finset V)) (f : Finset V → ℝ) (B : Finset (Box (Finset V))) (δ : ℝ) :=
  ∀ U : V → Rows V, (∀ i, U i ∈ axes f i) → ∃ b ∈ B, b.1 ⊆ univ.biUnion U ∧
    univ.biUnion U ⊆ b.2 ∧ μ.mass b.2 - μ.mass b.1 ≤ δ

lemma high_alarm {μ : Law (Finset V)} {B : Finset (Box (Finset V))}
    (book : Book μ f B δ) {z : Fin m → Finset V} (fit : fits f k z w)
    (he : 0 < ε) (ha : rounds ε a) (hm : 0 < m) (hd : a*δ ≤ ε/16) (hk : 0 < k)
    (h : ε/2 < μ.mass (event fun A => 99*k*f A < coverage w A)) (hf : Target f) :
    Alarm μ (B.image Prod.fst) a ε z := by
  obtain ⟨c,hc,hc'⟩ := floor_pos (fun A => coverage w A / (99*k))
  let b := fun A => (5/8)/(81*k*max c (f A))
  have pos (A) : 0 < 81*k*max c (f A) := by positivity
  obtain ⟨ν,hν,hx⟩ := clock_law (f := f) (b := b) fit.1
    (fun A => div_nonneg (by norm_num) (pos A).le)
    (fun A C h => div_le_div_of_nonneg_left (by norm_num) (pos C) (by gcongr))
  apply alarm_of_excess μ _ z _ h ν rings he ha hm _ _ hd
  · intro y hy
    obtain ⟨U,hu,e⟩ := hν y hy
    obtain ⟨p,hp,l,r,s⟩ := book U hu
    rw [e] at l r
    exact ⟨p.1,mem_image_of_mem _ hp,l,by linarith [μ.incl r]⟩
  · intro j
    have h1 : b (z j) * coverage w (z j) ≤ 5/8 := by
      have h2 : coverage w (z j) ≤ 81*k*max c (f (z j)) :=
        (fit.2 j).2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      unfold b
      rw [div_mul_eq_mul_div,div_le_iff₀ (pos _)]
      linarith
    have h2 := small_exp h1
    have h3 := hx (z j)
    have e (y) : bit (z j ∉ rings y) = 1 - bit (z j ∈ rings y) := by
      by_cases h : z j ∈ rings y <;> simp [bit,h]
    simp_rw [e] at h3
    rw [Law.sub,Law.const] at h3
    linarith
  · intro A hA
    rw [hx]
    apply large_exp
    have e := (mem_event _ _).mp hA
    have h0 : 0 < coverage w A := lt_of_le_of_lt (mul_nonneg (by positivity) (hf.nn A)) e
    have l := (le_div_iff₀ (by positivity : 0 < 99*k)).mp (hc' A (by positivity))
    have r : 99*k*max c (f A) ≤ coverage w A := by
      rcases max_choice c (f A) with h|h <;> rw [h] <;> linarith
    unfold b
    rw [div_mul_eq_mul_div,le_div_iff₀ (pos _)]
    linarith

lemma cut_gap {μ : Law (Finset V)} {p : Box (Finset V)} {C : Rows V}
    (f : Finset V → ℝ) (l : p.1 ⊆ C) (r : C ⊆ p.2) :
    cut f p.2 ⊆ cut f C ∧ μ.mass (cut f C) - μ.mass (cut f p.2) ≤ μ.mass p.2 - μ.mass p.1 := by
  constructor
  · intro A ha
    simp only [cut,mem_event] at ha ⊢
    exact ⟨ha.1,fun h => ha.2 (r h)⟩
  unfold Law.mass
  rw [← Law.sub,← Law.sub]
  apply μ.mono
  intro A
  simp only [cut,mem_event]
  by_cases hl : A ∈ p.1
  · simp [hl,l hl,r (l hl)]
  by_cases hm : A ∈ C
  · simp [hl,hm,r hm]
  by_cases hr : A ∈ p.2 <;> by_cases hz : 0 < f A <;> simp [hr,hl,hm,hz,bit]

def flag (f : Finset V → ℝ) (y : Draw V) := cut f (rings y)

lemma cut_book {μ : Law (Finset V)} {B : Finset (Box (Finset V))}
    (book : Book μ f B δ) (y : Draw V)
    (h : ∃ U : V → Rows V, (∀ i, U i ∈ axes f i) ∧ univ.biUnion U = rings y) :
    ∃ W ∈ B.image (fun p => cut f p.2), W ⊆ flag f y ∧
      μ.mass (flag f y) - μ.mass W ≤ δ := by
  obtain ⟨U,hu,e⟩ := h
  obtain ⟨p,hp,l,r,s⟩ := book U hu
  rw [e] at l r
  have u := cut_gap (μ := μ) (p := p) f l r
  exact ⟨cut f p.2, mem_image.mpr ⟨p,hp,rfl⟩,u.1,u.2.trans s⟩

lemma cut_marginal (ν : Law (Draw V)) {A : Finset V} (hz : 0 < f A) :
    ν.mean (fun y => bit (A ∈ flag f y)) = ν.mean (fun y => bit (A ∉ rings y)) := by
  apply congrArg ν.mean
  funext y
  rw [flag,cut, mem_event, and_iff_right hz]

lemma cut_zero (ν : Law (Draw V)) {A : Finset V} (hz : ¬0 < f A) :
    ν.mean (fun y => bit (A ∈ flag f y)) ≤ 47/100 := by
  have e (y : Draw V) : bit (A ∈ flag f y) = 0 := by
    apply no
    rw [flag,cut,mem_event]
    exact fun h => hz h.1
  simp_rw [e]
  rw [Law.const]
  norm_num

lemma miss_bound (ν : Law Y) (P : Y → Prop)
    (h : 53/100 ≤ ν.mean (fun y => bit (P y))) :
    ν.mean (fun y => bit (¬P y)) ≤ 47/100 := by
  have e (y) : bit (¬P y) = 1 - bit (P y) := by by_cases p : P y <;> simp [bit,p]
  simp_rw [e]
  rw [Law.sub,Law.const]
  linarith

lemma low_in (ν : Law (Draw V)) (A : Finset V) {c : ℝ}
    (hc' : 0 < f A → c ≤ f A) (hle : f A ≤ coverage w A)
    (hx : ν.mean (fun y => bit (A ∉ rings y)) =
      Real.exp (-((19/25)/max c (f A) * coverage w A))) :
    ν.mean (fun y => bit (A ∈ flag f y)) ≤ 47/100 := by
  by_cases hz : 0 < f A
  · rw [cut_marginal ν hz, hx]
    apply large_exp
    rw [max_eq_right (hc' hz),div_mul_eq_mul_div,le_div_iff₀ hz]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  · exact cut_zero ν hz

lemma low_out (ν : Law (Draw V)) (A : Finset V) {c : ℝ}
    (hc' : 0 < f A → c ≤ f A) (hw : ∀ E, 0 ≤ w E) (h : 11*coverage w A < 9*f A)
    (hx : ν.mean (fun y => bit (A ∉ rings y)) =
      Real.exp (-((19/25)/max c (f A) * coverage w A))) :
    ν.mean (fun y => bit (A ∉ flag f y)) ≤ 47/100 := by
  have ho : 0 ≤ coverage w A := sum_nonneg fun E _ =>
    mul_nonneg (hw E) (by unfold hit;split <;> norm_num)
  have hz : 0 < f A := by linarith
  apply miss_bound ν (fun y => A ∈ flag f y)
  rw [cut_marginal ν hz,hx]
  apply small_exp
  rw [max_eq_right (hc' hz),div_mul_eq_mul_div,div_le_iff₀ hz]
  linarith

def lowThreshold (f : Finset V → ℝ) (c : ℝ) (A : Finset V) := (19/25)/max c (f A)

lemma low_law (f : Finset V → ℝ) {c : ℝ} (hc : 0 < c) (hw : ∀ E, 0 ≤ w E) :
    ∃ ν : Law (Draw V),
      (∀ y, 0 < ν.p y → ∃ U : V → Rows V, (∀ i, U i ∈ axes f i) ∧ univ.biUnion U = rings y) ∧
      ∀ A, ν.mean (fun y => bit (A ∉ rings y)) =
        Real.exp (-(lowThreshold f c A * coverage w A)) := by
  have pos (A) : 0 < max c (f A) := lt_of_lt_of_le hc (le_max_left _ _)
  apply clock_law (f := f) (b := lowThreshold f c) hw
  · exact fun A => div_nonneg (by norm_num) (pos A).le
  · exact fun A C e => div_le_div_of_nonneg_left (by norm_num) (pos C) (max_le_max le_rfl e)

def badLow (f w : Finset V → ℝ) := event fun A => 11*coverage w A < 9*f A

def lowFamily (B : Finset (Box (Finset V))) (f : Finset V → ℝ) :=
  B.image (fun p => cut f p.2)

lemma low_apply {μ : Law (Finset V)} {B : Finset (Box (Finset V))} {z : Fin m → Finset V}
    (ν : Law (Draw V)) (he : 0 < ε) (ha : rounds ε a) (hm : 0 < m) (hd : a*δ ≤ ε/16)
    (h : ε/2 < μ.mass (badLow f w))
    (h1 : ∀ j, ν.mean (fun y => bit (z j ∈ flag f y)) ≤ 47/100)
    (h2 : ∀ A ∈ badLow f w, ν.mean (fun y => bit (A ∉ flag f y)) ≤ 47/100)
    (h3 : ∀ y, 0 < ν.p y → ∃ W ∈ lowFamily B f, W ⊆ flag f y ∧
      μ.mass (flag f y) - μ.mass W ≤ δ) :
    Alarm μ (lowFamily B f) a ε z :=
  alarm_of_excess μ (lowFamily B f) z (badLow f w) h ν (flag f) he ha hm h1 h2 hd h3

lemma low_inputs {μ : Law (Finset V)} {B : Finset (Box (Finset V))}
    (book : Book μ f B δ) {z : Fin m → Finset V} (fit : fits f k z w)
    (he : 0 < ε) (ha : rounds ε a) (hm : 0 < m) (hd : a*δ ≤ ε/16)
    (h : ε/2 < μ.mass (badLow f w)) {c : ℝ} (hc' : ∀ A, 0 < f A → c ≤ f A)
    (ν : Law (Draw V))
    (hν : ∀ y, 0 < ν.p y → ∃ U : V → Rows V, (∀ i, U i ∈ axes f i) ∧ univ.biUnion U = rings y)
    (hx : ∀ A, ν.mean (fun y => bit (A ∉ rings y)) =
        Real.exp (-(lowThreshold f c A * coverage w A))) :
    Alarm μ (lowFamily B f) a ε z := by
  apply low_apply ν he ha hm hd h
  · intro j
    apply low_in (w := w) (f := f) (c := c) ν (z j) (hc' (z j)) (fit.2 j).1
    exact hx (z j)
  · intro A hA
    apply low_out (w := w) (f := f) (c := c) ν A (hc' A) fit.1
    · exact (mem_event (fun R => 11*coverage w R < 9*f R) A).mp hA
    · exact hx A
  · exact fun y hy => cut_book book y (hν y hy)

lemma low_alarm {μ : Law (Finset V)} {B : Finset (Box (Finset V))}
    (book : Book μ f B δ) {z : Fin m → Finset V} (fit : fits f k z w)
    (he : 0 < ε) (ha : rounds ε a) (hm : 0 < m) (hd : a*δ ≤ ε/16)
    (h : ε/2 < μ.mass (badLow f w)) :
    Alarm μ (lowFamily B f) a ε z := by
  obtain ⟨c,hc,hc'⟩ := floor_pos f
  obtain ⟨ν,hν,hx⟩ := low_law f hc fit.1
  exact low_inputs book fit he ha hm hd h hc' ν hν hx

lemma dichotomy {μ : Law (Finset V)} (hk : 0 < k)
    (h : ε < μ.mass (outside f (predict w k) k)) :
    ε/2 < μ.mass (event fun A => 99*k*f A < coverage w A) ∨
    ε/2 < μ.mass (event fun A => 11*coverage w A < 9*f A) := by
  by_contra! e
  apply h.not_ge
  have s := add_le_add e.1 e.2
  rw [show ε/2+ε/2 = ε by ring] at s
  apply le_trans _ s
  unfold Law.mass
  rw [← Law.add]
  apply μ.mono
  intro A
  simp only [outside,mem_event,predict]
  by_cases hl : 99*k*f A < coverage w A
  · exact (bit_le _).trans (by rw [yes hl];exact le_add_of_nonneg_right (bit_nn _))
  by_cases hr : 11*coverage w A < 9*f A
  · exact (bit_le _).trans (by rw [yes hr];exact le_add_of_nonneg_left (bit_nn _))
  have l : coverage w A / (99*k) ≤ f A := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have r : f A ≤ 121*k*(coverage w A/(99*k)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (le_of_not_gt hr) hk.le]
  rw [no (not_not.mpr (And.intro l r))]
  exact add_nonneg (bit_nn _) (bit_nn _)
end Cube.Stat
end

/-! ## Learner -/
noncomputable section
open Finset
open scoped Classical
namespace Cube.Stat
variable {X I Y V : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

open Cube

variable {m a : ℕ} {k ε η : ℝ} {f : Finset V → ℝ}

theorem uniform_generalization (hf : Target f) (hn : 0 < Fintype.card V)
    (μ : Law (Finset V)) (he : 0 < ε) (he' : ε < 1) (hu : 0 < η) (hu' : η < 1)
    (ha : rounds ε a) (hm : samples (Fintype.card V) ε η a ≤ m)
    (hk : 0 < k) :
    (μ.iid m).mean (fun z => bit (∃ w, fits f k z w ∧ ε < μ.mass (outside f (predict w k) k))) ≤ η := by
  have he2 := Real.log_pos (show 1 < 200/ε by rw [lt_div_iff₀ he];linarith)
  have hap : 0 < (a:ℝ) := by unfold rounds at ha;linarith
  have han : 0 < a := by exact_mod_cast hap
  have hn' : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hn
  have hm' : 0 < m := by
    have hh : 1 ≤ (a:ℝ) := by exact_mod_cast han
    have h0 := Real.log_pos (show 1 < 200*Real.exp 1*a/ε by
      rw [lt_div_iff₀ he]
      nlinarith [Real.add_one_le_exp 1])
    have h1 := Real.log_pos (show 1 < 2/η by rw [lt_div_iff₀ hu];linarith)
    have h2 : 0 < (m:ℝ) := lt_of_lt_of_le (by unfold samples;positivity) hm
    exact_mod_cast h2
  let n : ℝ := Fintype.card V
  let d := ε/(16*a*n)
  have hd : 0 < d := by unfold d n; positivity
  have de : (a:ℝ) * (n*d) ≤ ε/16 := by
    have n0 : 0 < n := hn'
    unfold d
    exact le_of_eq (by field_simp)
  obtain ⟨B,hB,hD⟩ := brackets μ (axes f) (axes_chain f) hn hd
  have book : Book μ f B (n*d) := hD
  let up := B.image Prod.fst
  let low := lowFamily B f
  have point (z : Fin m → Finset V) :
      bit (∃ w, fits f k z w ∧ ε < μ.mass (outside f (predict w k) k)) ≤
      bit (Alarm μ up a ε z) + bit (Alarm μ low a ε z) := by
    by_cases h : ∃ w, fits f k z w ∧ ε < μ.mass (outside f (predict w k) k)
    · rw [yes h]
      obtain ⟨w,fit,err⟩ := h
      rcases dichotomy hk err with hh|hl
      · rw [yes (show Alarm μ up a ε z from high_alarm book fit he ha hm' de hk hh hf)]
        exact le_add_of_nonneg_right (bit_nn _)
      · rw [yes (show Alarm μ low a ε z from low_alarm book fit he ha hm' de hl)]
        exact le_add_of_nonneg_left (bit_nn _)
    · rw [no h]; exact add_nonneg (bit_nn _) (bit_nn _)
  apply ((μ.iid m).mono point).trans
  rw [Law.add]
  apply (add_le_add (alarm_bound μ up a m ε) (alarm_bound μ low a m ε)).trans
  apply le_trans _ (threshold _ hn he he' hu hu' han hm)
  have huB : (up.card : ℝ) ≤ width n d ^ Fintype.card V :=
    (Nat.cast_le.mpr card_image_le).trans hB
  have hlB : (low.card : ℝ) ≤ width n d ^ Fintype.card V :=
    (Nat.cast_le.mpr (card_image_le (s := B) (f := fun p => cut f p.2))).trans hB
  rw [two_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) huB _) (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlB _) (Real.exp_pos _).le

def kappa (V : Type) [Fintype V] : ℝ := (⌈(Fintype.card V : ℝ)^((1:ℝ)/3)⌉₊ : ℝ)

def FitLabels (s : Fin m → Finset V × ℝ) (w : Finset V → ℝ) :=
  (∀ E, 0 ≤ w E) ∧ ∀ j, (s j).2 ≤ coverage w (s j).1 ∧
      coverage w (s j).1 ≤ 81*kappa V*(s j).2

def observations (f : Finset V → ℝ) (z : Fin m → Finset V) := fun j => (z j, f (z j))

/-- A sample-only selector. This specification gives no complexity bound. -/
def select (s : Fin m → Finset V × ℝ) :=
  if h : ∃ w, FitLabels s w then Classical.choose h else fun _ => (0:ℝ)

lemma selector_fits (hf : Target f) (hn : 0 < Fintype.card V) (z : Fin m → Finset V) :
    fits f (kappa V) z (select (observations f z)) := by
  obtain ⟨w,hw,h⟩ := all_sets f hn hf.empty (fun _ _ e => hf.mono e) hf.submod
  have ex : ∃ w, FitLabels (observations f z) w := by
    refine ⟨w,hw,fun j => ⟨(h (z j)).1,(h (z j)).2.trans ?_⟩⟩
    apply mul_le_mul_of_nonneg_right _ (hf.nn (z j))
    have c : (Fintype.card V:ℝ)^((1:ℝ)/3) ≤ kappa V := Nat.le_ceil _
    have r : 0 ≤ kappa V := by unfold kappa; positivity
    linarith
  unfold select
  rw [dite_eq_left ex]
  exact Classical.choose_spec ex

/-- The statistical PMAC conclusion. The only data passed to the prediction
    rule are the training pairs and the fresh set. -/
theorem pmac (hf : Target f) (hn : 0 < Fintype.card V)
    (μ : Law (Finset V)) (he : 0 < ε) (he' : ε < 1) (hu : 0 < η) (hu' : η < 1)
    (ha : rounds ε a) (hm : samples (Fintype.card V) ε η a ≤ m) :
    (μ.iid m).mean (fun z => bit (ε < μ.mass
      (outside f (predict (select (observations f z)) (kappa V)) (kappa V)))) ≤ η := by
  have hk : 0 < kappa V := by
    have h : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
    exact (Real.rpow_pos_of_pos h ((1:ℝ)/3)).trans_le (Nat.le_ceil _)
  apply le_trans _ (uniform_generalization hf hn μ he he' hu hu' ha hm hk)
  exact (μ.iid m).mono fun z => bit_mono fun h => ⟨_,selector_fits hf hn z,h⟩

end Cube.Stat
end
