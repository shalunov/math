import KoebeWork.Base

/-! An elementary winding argument for a triangular map. Choose an observation
point off the edge lines and horizontal vertex lines. Count signed crossings
of the positive horizontal ray, so the two orientations of each edge cancel. -/
noncomputable section
namespace PlanarHost.PackingData.Sep
open SimpleGraph Finset
open scoped Classical
universe u

/-- The actual coordinates are translated so the observation point is zero. -/
def side {V : Type u} (x y : V → ℝ) (i j : V) := x i * y j - y i * x j

theorem reverse {V : Type u} (x y : V → ℝ) (i j : V) :
    side x y j i = -side x y i j := by unfold side; ring

def hit (a b d : ℝ) : ℤ :=
  if a < 0 ∧ 0 < b ∧ 0 < d then 1 else if 0 < a ∧ b < 0 ∧ d < 0 then -1 else 0

theorem hit_rev (a b d : ℝ) : hit b a (-d) = -hit a b d := by
  simp only [hit, neg_lt_zero, neg_pos, and_comm, and_assoc, and_left_comm]
  split_ifs <;> first | rfl | linarith

def index (A B C : ℝ) : ℤ :=
  if 0 < A ∧ 0 < B ∧ 0 < C then 1 else if A < 0 ∧ B < 0 ∧ C < 0 then -1 else 0

private def Law (a b c A B C : ℝ) : Prop :=
  hit a b A + hit b c B + hit c a C = index A B C

private lemma Law.rot {a b c A B C : ℝ} (h : Law a b c A B C) :
    Law b c a B C A := by
  unfold Law index at *
  simpa only [and_comm, and_assoc, and_left_comm, add_comm, add_assoc, add_left_comm] using h

private lemma same {a b c A B C : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : A*c + B*a + C*b = 0) : Law a b c A B C := by
  have hn : ¬ (0 < A ∧ 0 < B ∧ 0 < C) := by
    rintro ⟨u,v,w⟩
    exact (show 0 < A*c + B*a + C*b by positivity).ne' h
  have hp : ¬ (A < 0 ∧ B < 0 ∧ C < 0) := by
    rintro ⟨u,v,w⟩
    exact (add_neg (add_neg (mul_neg_of_neg_of_pos u hc)
      (mul_neg_of_neg_of_pos v ha)) (mul_neg_of_neg_of_pos w hb)).ne h
  simp [Law, hit, index, ha.not_gt, hb.not_gt, hc.not_gt, hn, hp]

private lemma mixed {a b c A B C : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (hB : B ≠ 0) (hC : C ≠ 0) (h : A*c + B*a + C*b = 0) : Law a b c A B C := by
  rcases lt_or_gt_of_ne hB with v|v <;> rcases lt_or_gt_of_ne hC with w|w
  · have u : A < 0 := by
      by_contra! e
      linarith [mul_nonpos_of_nonneg_of_nonpos e hc.le, mul_neg_of_neg_of_pos v ha,
        mul_neg_of_neg_of_pos w hb]
    simp [Law, hit, index, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt, u, u.not_gt, v, w, w.not_gt]
  · simp [Law, hit, index, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt, v, v.not_gt, w, w.not_gt]
  · simp [Law, hit, index, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt, v.not_gt, w.not_gt]
  · have u : 0 < A := by
      by_contra! e
      linarith [mul_nonneg_of_nonpos_of_nonpos e hc.le, mul_pos v ha, mul_pos w hb]
    simp [Law, hit, index, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt, u, v, v.not_gt, w]

private lemma flip_hit (a b d : ℝ) : hit (-a) (-b) (-d) = -hit a b d := by
  simp only [hit, neg_lt_zero, neg_pos]
  split_ifs <;> first | rfl | linarith

private lemma Law.flip {a b c A B C : ℝ} (h : Law (-a) (-b) (-c) (-A) (-B) (-C)) :
    Law a b c A B C := by
  have eq : index (-A) (-B) (-C) = -index A B C := by
    simp only [index, neg_lt_zero, neg_pos]
    split_ifs <;> first | rfl | linarith
  unfold Law at *
  rw [flip_hit, flip_hit, flip_hit, eq] at h
  omega

private lemma crossing {a b c A B C : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (h : A*c + B*a + C*b = 0) :
    Law a b c A B C := by
  rcases lt_or_gt_of_ne ha with u|u <;> rcases lt_or_gt_of_ne hb with v|v <;>
    rcases lt_or_gt_of_ne hc with w|w
  · exact (same (neg_pos.mpr u) (neg_pos.mpr v) (neg_pos.mpr w) (A := -A) (B := -B) (C := -C)
      (by simpa only [neg_mul_neg] using h)).flip
  · exact (mixed (neg_pos.mpr u) (neg_pos.mpr v) (neg_lt_zero.mpr w)
      (neg_ne_zero.mpr hB) (neg_ne_zero.mpr hC) (A := -A) (by simpa only [neg_mul_neg] using h)).flip
  · apply Law.flip
    exact (mixed (neg_pos.mpr w) (neg_pos.mpr u) (neg_lt_zero.mpr v)
      (neg_ne_zero.mpr hA) (neg_ne_zero.mpr hB) (A := -C) (by simp only [neg_mul_neg]; linarith)).rot
  · exact (mixed v w u hC hA (A := B) (by linarith)).rot.rot
  · apply Law.flip
    exact (mixed (neg_pos.mpr v) (neg_pos.mpr w) (neg_lt_zero.mpr u)
      (neg_ne_zero.mpr hC) (neg_ne_zero.mpr hA) (A := -B) (by simp only [neg_mul_neg]; linarith)).rot.rot
  · exact (mixed w u v hA hB (A := C) (by linarith)).rot
  · exact mixed u v w hB hC h
  · exact same u v w h

variable {V : Type u} {G : SimpleGraph V} {a b c : V}

def Generic (G : SimpleGraph V) (x y : V → ℝ) : Prop :=
  (∀ i, y i ≠ 0) ∧ ∀ i j, G.Adj i j → side x y i j ≠ 0

def area (x y : V → ℝ) (i j k : V) :=
  (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)

def Oriented (P : PackingData G a b c) (x y : V → ℝ) : Prop :=
  ∀ i j k, P.t i j k → (P.Outer i j k → area x y i j k < 0) ∧
    (¬ P.Outer i j k → 0 < area x y i j k)

theorem area_eq (x y : V → ℝ) (i j k : V) :
    area x y i j k = side x y i j + side x y j k + side x y k i := by
  unfold area side; ring

def weight (P : PackingData G a b c) (x y : V → ℝ) (d : G.Dart) : ℤ :=
  index (side x y d.fst d.snd) (side x y d.snd (P.third d)) (side x y (P.third d) d.fst)

theorem weight_rot (P : PackingData G a b c) (x y : V → ℝ) (d : G.Dart) :
    weight P x y (P.rot d) = weight P x y d := by
  have hr : P.third (P.rot d) = d.fst := P.rot_two_snd d
  have hs : (P.rot d).snd = P.third d := rfl
  simp only [weight, index, hr, hs, rot_fst, and_comm, and_left_comm]

theorem winding [Fintype G.Dart] (P : PackingData G a b c) {x y : V → ℝ}
    (hg : Generic G x y) : ∑ d, weight P x y d = 0 := by
  let H (d : G.Dart) := hit (y d.fst) (y d.snd) (side x y d.fst d.snd)
  let S : Equiv.Perm G.Dart := Dart.symm_involutive.toPerm
  have hs (d : G.Dart) : H (S d) = -H d := by
    change hit (y d.snd) (y d.fst) (side x y d.snd d.fst) = _
    rw [reverse x y d.fst, hit_rev]
  have hz : ∑ d, H d = 0 := by
    have h := Equiv.sum_comp S H
    simp_rw [hs, Finset.sum_neg_distrib] at h
    omega
  have hi (d : G.Dart) : weight P x y d = H d + H (P.rot d) + H (P.rot (P.rot d)) := by
    have hr := P.rot_face d
    have hj := P.cyclic _ _ _ hr
    have hk := P.cyclic _ _ _ hj
    have h := crossing (hg.1 d.fst) (hg.1 d.snd) (hg.1 (P.rot d).snd)
      (hg.2 _ _ d.adj) (hg.2 _ _ (P.edge _ _ _ hj)) (hg.2 _ _ (P.edge _ _ _ hk))
      (by unfold side; ring)
    unfold H
    rw [rot_fst, rot_fst, rot_two_snd]
    exact Eq.symm h
  simp_rw [hi, sum_add_distrib]
  have h₂ := Equiv.sum_comp P.rot (fun d => H (P.rot d))
  rw [h₂, Equiv.sum_comp P.rot H, hz]
  rfl

variable {P : PackingData G a b c} {x y : V → ℝ}

def Covers (x y : V → ℝ) (i j k : V) : Prop :=
  0 < side x y i j ∧ 0 < side x y j k ∧ 0 < side x y k i

def Inside (a b c : V) (x y : V → ℝ) : Prop :=
  side x y a b < 0 ∧ side x y b c < 0 ∧ side x y c a < 0

theorem covers_weight {i j k : V} (ht : P.t i j k) (h : Covers x y i j k) :
    weight P x y ⟨(i,j), P.edge _ _ _ ht⟩ = 1 := by
  let d : G.Dart := ⟨(i,j), P.edge _ _ _ ht⟩
  have hk : P.third d = k := P.third_eq d ht
  change weight P x y d = 1
  rw [weight, hk]
  exact ite_eq_left h

private theorem neg_outer (ho : Oriented P x y) {d : G.Dart} (hw : weight P x y d < 0) :
    P.Outer d.fst d.snd (P.third d) ∧ Inside a b c x y := by
  unfold weight index at hw
  split_ifs at hw with h h' <;> try omega
  have hout : P.Outer d.fst d.snd (P.third d) := by
    by_contra hi
    have ht := (ho _ _ _ (P.third_face d)).2 hi
    rw [area_eq] at ht
    linarith
  refine ⟨hout,?_⟩
  unfold Inside
  rcases hout with ⟨ha,hb,hc⟩|⟨hb,hc,ha⟩|⟨hc,ha,hb⟩ <;>
    rw [ha,hb,hc] at h' <;> exact ⟨by tauto,by tauto,by tauto⟩

theorem inside_of_weight [Fintype G.Dart] (ho : Oriented P x y) (hg : Generic G x y)
    {d : G.Dart} (hw : weight P x y d = 1) : Inside a b c x y := by
  by_contra hn
  have hp (z : G.Dart) (_ : z ∈ univ) : 0 ≤ weight P x y z :=
    le_of_not_gt (fun h => hn (neg_outer ho h).2)
  have hs := sum_pos' hp ⟨d,mem_univ _,hw.symm ▸ (show (0:ℤ) < 1 by decide)⟩
  rw [winding P hg] at hs
  omega

private def tick (d z : G.Dart) : ℤ := if z = d then 1 else 0

private def triple (P : PackingData G a b c) (d z : G.Dart) : ℤ :=
  tick d z + tick (P.rot d) z + tick (P.rot (P.rot d)) z

private theorem triple_sum [Fintype G.Dart] (P : PackingData G a b c) (d : G.Dart) :
    ∑ z, triple P d z = 3 := by
  simp only [triple, tick, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rfl

private theorem triple_cases (P : PackingData G a b c) (d z : G.Dart) :
    (d ≠ z ∧ P.rot d ≠ z ∧ P.rot (P.rot d) ≠ z ∧ triple P d z = 0) ∨
      ((d = z ∨ P.rot d = z ∨ P.rot (P.rot d) = z) ∧ triple P d z = 1) := by
  have h₁ : d ≠ P.rot d := fun e => d.fst_ne_snd (congrArg (fun w : G.Dart => w.fst) e)
  have h₂ : P.rot d ≠ P.rot (P.rot d) := P.rot.injective.ne h₁
  have h₃ : P.rot (P.rot d) ≠ d := by
    intro h
    have u := congrArg P.rot h
    rw [rot_three] at u
    exact h₁ u
  by_cases e : z = d
  · exact .inr ⟨.inl e.symm, by simp [triple,tick,e,h₁,h₃.symm]⟩
  by_cases f : z = P.rot d
  · exact .inr ⟨.inr (.inl f.symm), by simp [triple,tick,f,h₁.symm,h₂]⟩
  by_cases g : z = P.rot (P.rot d)
  · exact .inr ⟨.inr (.inr g.symm), by simp [triple,tick,g,h₃,h₂.symm]⟩
  exact .inl ⟨Ne.symm e,Ne.symm f,Ne.symm g,by simp [triple,tick,e,f,g]⟩

private theorem no_multiple [Fintype G.Dart] (ho : Oriented P x y) (hg : Generic G x y)
    {d z : G.Dart} (hd : weight P x y d = 1) (hz : weight P x y z = 1) :
    d = z ∨ P.rot d = z ∨ P.rot (P.rot d) = z := by
  let o : G.Dart := ⟨(a,b),P.edge _ _ _ P.outer⟩
  have oc : (P.rot o).snd = c := P.third_eq o P.outer
  have hneg {p : G.Dart} (h : weight P x y p < 0) :
      o = p ∨ P.rot o = p ∨ P.rot (P.rot o) = p := by
    rcases (neg_outer ho h).1 with ⟨ha,hb,_⟩|⟨hb,hc,_⟩|⟨hc,ha,_⟩
    · exact .inl (Dart.ext _ _ (Prod.ext ha.symm hb.symm))
    · exact .inr (.inl (Dart.ext _ _ (Prod.ext hb.symm (oc.trans hc.symm))))
    · exact .inr (.inr (Dart.ext _ _ (Prod.ext (oc.trans hc.symm)
        ((P.rot_two_snd o).trans ha.symm))))
  let f (p : G.Dart) := weight P x y p + triple P o p - triple P d p
  have hp (p : G.Dart) (_ : p ∈ univ) : 0 ≤ f p := by
    have hn : 0 ≤ weight P x y p + triple P o p := by
      rcases triple_cases P o p with ⟨u,v,w,t⟩ | ⟨_,t⟩
      · rw [t,add_zero]
        exact le_of_not_gt (fun h => (hneg h).elim u (fun e => e.elim v w))
      · rw [t]
        unfold weight index
        split_ifs <;> omega
    unfold f
    rcases triple_cases P d p with ⟨_,_,_,t⟩|⟨e,t⟩
    · omega
    have he : weight P x y p = 1 := by
      rcases e with rfl|rfl|rfl <;> simp only [weight_rot, hd]
    rcases triple_cases P o p with ⟨_,_,_,u⟩ | ⟨_,u⟩ <;> omega
  rcases triple_cases P d z with ⟨_,_,_,t⟩ | ⟨e,_⟩
  · have hpos : 0 < f z := by
      unfold f
      rcases triple_cases P o z with ⟨_,_,_,u⟩ | ⟨_,u⟩ <;> omega
    have hs := sum_pos' hp ⟨z,mem_univ _,hpos⟩
    unfold f at hs
    rw [sum_sub_distrib,sum_add_distrib,winding P hg, triple_sum, triple_sum] at hs
    omega
  · exact e

/-- Two covering faces coincide up to rotation. Their selected first
vertices must either agree or be joined by an edge. -/
theorem covers_adj [Fintype G.Dart] (ho : Oriented P x y) (hg : Generic G x y)
    {i j k l m n : V} (h : P.t i k l) (h' : P.t j m n)
    (w : Covers x y i k l) (w' : Covers x y j m n) (hne : i ≠ j) :
    G.Adj i j := by
  let d : G.Dart := ⟨(i,k),P.edge _ _ _ h⟩
  let e : G.Dart := ⟨(j,m),P.edge _ _ _ h'⟩
  have hm : d = e ∨ P.rot d = e ∨ P.rot (P.rot d) = e :=
    no_multiple ho hg (covers_weight h w) (covers_weight h' w')
  rcases hm with u|u|u
  · exact False.elim (hne (congrArg (fun p : G.Dart => p.fst) u))
  · have hj : k = j := congrArg (fun p : G.Dart => p.fst) u
    exact hj ▸ P.edge _ _ _ h
  · have hj : l = j := (P.third_eq d h).symm.trans (congrArg (fun p : G.Dart => p.fst) u)
    exact hj ▸ (P.edge _ _ _ (P.cyclic _ _ _ (P.cyclic _ _ _ h))).symm

end PlanarHost.PackingData.Sep
