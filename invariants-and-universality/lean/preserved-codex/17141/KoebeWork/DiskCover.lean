import KoebeWork.Geometry
import KoebeWork.SepGeometry

/-! Coverage of the marked disk by its oriented triangles. The hypotheses
involve only the signs of the triangular areas. No metric information
about circles, tangencies or edge lengths is used. -/

namespace PlanarHost.PackingData
noncomputable section
open SimpleGraph Filter Topology
open scoped Classical
universe u

variable {V : Type u} {G : SimpleGraph V} {a b c : V}
variable {P : PackingData G a b c} {x y : V → ℝ} {i j k : V}

namespace Sep

/-- Signed doubled area of the directed edge and the observation point. -/
def atSide (x y : V → ℝ) (i j : V) (q : ℝ × ℝ) :=
  side (shift x q.1) (shift y q.2) i j

def triangle (x y : V → ℝ) (i j k : V) : Set (ℝ × ℝ) :=
  {q | 0 ≤ atSide x y i j q ∧ 0 ≤ atSide x y j k q ∧ 0 ≤ atSide x y k i q}

def openTriangle (x y : V → ℝ) (i j k : V) : Set (ℝ × ℝ) :=
  {q | 0 < atSide x y i j q ∧ 0 < atSide x y j k q ∧ 0 < atSide x y k i q}

theorem continuous_atSide (x y : V → ℝ) (i j : V) : Continuous (atSide x y i j) := by
  unfold atSide side shift
  fun_prop

theorem triangle_closed (x y : V → ℝ) (i j k : V) : IsClosed (triangle x y i j k) :=
  (isClosed_le continuous_const (continuous_atSide x y i j)).inter
    ((isClosed_le continuous_const (continuous_atSide x y j k)).inter
      (isClosed_le continuous_const (continuous_atSide x y k i)))

theorem triangle_open (x y : V → ℝ) (i j k : V) : IsOpen (openTriangle x y i j k) :=
  (isOpen_lt continuous_const (continuous_atSide x y i j)).inter
    ((isOpen_lt continuous_const (continuous_atSide x y j k)).inter
      (isOpen_lt continuous_const (continuous_atSide x y k i)))

theorem strict_subset : openTriangle x y i j k ⊆ triangle x y i j k :=
  fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩

private def along (q z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1-t)*q.1 + t*z.1,(1-t)*q.2 + t*z.2)

private theorem towards (q z : ℝ × ℝ) : Tendsto (along q z) (𝓝 0) (𝓝 q) := by
  have hc : Continuous (along q z) := by unfold along; fun_prop
  simpa only [show along q z 0 = q by simp [along]] using hc.continuousAt (x := 0) |>.tendsto

private theorem affine (x y : V → ℝ) (i j : V) (q z : ℝ × ℝ) (t : ℝ) :
    atSide x y i j (along q z t) = (1-t)*atSide x y i j q + t*atSide x y i j z := by
  unfold atSide side shift along
  dsimp
  ring

theorem open_nonempty (h : 0 < area x y i j k) : (openTriangle x y i j k).Nonempty := by
  let z : ℝ × ℝ := ((x i + x j + x k)/3,(y i + y j + y k)/3)
  refine ⟨z,?_,?_,?_⟩
  all_goals
    unfold area at h
    simp only [z,atSide,side,shift]
    linarith

theorem closure_triangle (ha : 0 < area x y i j k) :
    closure (openTriangle x y i j k) = triangle x y i j k := by
  refine Set.Subset.antisymm (closure_minimal strict_subset (triangle_closed _ _ _ _ _)) ?_
  intro q hq
  obtain ⟨z,hz⟩ := open_nonempty ha
  apply mem_closure_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (towards q z))
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with t ht ht'
  have pos (v w) (h : 0 ≤ atSide x y v w q) (k : 0 < atSide x y v w z) :
      0 < atSide x y v w (along q z t) := by
    rw [affine]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) h)
      (mul_pos (show 0 < t from ht) k)
  exact ⟨pos _ _ hq.1 hz.1,pos _ _ hq.2.1 hz.2.1,pos _ _ hq.2.2 hz.2.2⟩

theorem interior_triangle (ha : 0 < area x y i j k) :
    interior (triangle x y i j k) = openTriangle x y i j k := by
  refine Set.Subset.antisymm ?_ (interior_maximal strict_subset (triangle_open _ _ _ _ _))
  intro q hq
  obtain ⟨z,hz⟩ := open_nonempty ha
  have h := (towards q z).eventually (mem_interior_iff_mem_nhds.mp hq)
  obtain ⟨t,ht,ht'⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0))).and
    eventually_mem_nhdsWithin).exists
  have pos (v w) (hu : 0 ≤ atSide x y v w (along q z t)) (hv : 0 < atSide x y v w z) :
      0 < atSide x y v w q := by
    by_contra! hn
    change t < 0 at ht'
    rw [affine] at hu
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-t by linarith) hn,
      mul_neg_of_neg_of_pos ht' hv]
  exact ⟨pos _ _ ht.1 hz.1,pos _ _ ht.2.1 hz.2.1,pos _ _ ht.2.2 hz.2.2⟩

private theorem dense_affine {L : ℝ × ℝ → ℝ}
    (h : ∀ q z t, L (along q z t) = (1-t)*L q + t*L z)
    (z : ℝ × ℝ) (hz : L z ≠ 0) : Dense {q | L q ≠ 0} := by
  intro q
  by_cases hq : L q = 0
  · apply mem_closure_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (towards q z))
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [h,hq,mul_zero,zero_add]
    exact mul_ne_zero (show 0 < t from ht).ne' hz
  · exact subset_closure hq

def regularPoints (G : SimpleGraph V) (x y : V → ℝ) : Set (ℝ × ℝ) :=
  {q | Generic G (shift x q.1) (shift y q.2)}

/-- Avoiding the finitely many supporting and horizontal lines is a dense condition. -/
theorem dense_regular [Finite V] (ho : Oriented P x y) : Dense (regularPoints G x y) := by
  have : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  let L : V ⊕ G.Dart → ℝ × ℝ → ℝ := Sum.elim (fun i q => y i - q.2)
    (fun d => atSide x y d.fst d.snd)
  let U (z) := {q | L z q ≠ 0}
  have hu (z) : IsOpen (U z) := by
    apply isOpen_ne_fun _ continuous_const
    cases z with
    | inl i => exact continuous_const.sub continuous_snd
    | inr d => exact continuous_atSide x y d.fst d.snd
  have hd (z) : Dense (U z) := by
    cases z with
    | inl i =>
      change Dense {q : ℝ × ℝ | y i-q.2 ≠ 0}
      apply dense_affine _ (0,y i+1)
      · dsimp; linarith
      · intro q z t
        simp only [along]
        ring
    | inr d =>
      apply dense_affine (affine x y d.fst d.snd) (x (P.third d),y (P.third d))
      have he : atSide x y d.fst d.snd (x (P.third d),y (P.third d)) =
          area x y d.fst d.snd (P.third d) := by
        simp only [atSide, side, shift, area]
        ring
      rw [he]
      have h := ho _ _ _ (P.third_face d)
      by_cases e : P.Outer d.fst d.snd (P.third d)
      · exact (h.1 e).ne
      · exact (h.2 e).ne'
  have dens (s : Finset (V ⊕ G.Dart)) : Dense (⋂ z ∈ s, U z) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih =>
      rw [Finset.set_biInter_insert]
      exact (hd v).inter_of_isOpen_left ih (hu v)
  let := Fintype.ofFinite V
  apply (dens Finset.univ).mono
  intro q h
  simp only [Set.mem_iInter,Finset.mem_univ,forall_const] at h
  exact ⟨fun i => h (.inl i), fun i j hij => h (.inr ⟨(i,j),hij⟩)⟩

/-- To contain the closed triangle, a closed set need only contain the
generic points of the open triangle. -/
theorem fill [Finite V] (ho : Oriented P x y) (ha : 0 < area x y i j k)
    {S : Set (ℝ × ℝ)} (hs : IsClosed S)
    (h : ∀ q ∈ openTriangle x y i j k, q ∈ regularPoints G x y → q ∈ S) :
    triangle x y i j k ⊆ S := by
  rw [← closure_triangle ha]
  apply closure_minimal _ hs
  intro q hq
  have hc : q ∈ closure (openTriangle x y i j k ∩ regularPoints G x y) :=
    (triangle_open _ _ _ _ _).inter_closure ⟨hq,dense_regular ho q⟩
  exact closure_minimal (fun z hz => h z hz.1 hz.2) hs hc

open Finset

/-- Each orbit in the dart sum has three equal summands. Dividing by
three gives a signed count on faces with no choice of preferred dart. -/
private theorem face_winding [Fintype G.Dart] [Fintype P.Face]
    (hg : Generic G x y) (w : P.Face → ℤ) (hw : ∀ d, w (P.face d) = weight P x y d) :
    ∑ f, w f = 0 := by
  have h := sum_fiberwise_of_maps_to' (s := univ) (t := univ) (g := P.face)
    (fun _ _ => mem_univ _) w
  simp only [sum_const, P.face_fibers, hw, winding P hg] at h
  rw [sum_nsmul,nsmul_eq_mul] at h
  omega

/-- A generic point in the marked triangle belongs to exactly one
positive face. Equality here is equality of cyclic face orbits. -/
theorem unique_cover [Finite V] (ho : Oriented P x y) (hg : Generic G x y)
    (hi : Inside a b c x y) :
    ∃ d : G.Dart, ¬ P.Outer d.fst d.snd (P.third d) ∧ Covers x y d.fst d.snd (P.third d) ∧
      ∀ e : G.Dart, Covers x y e.fst e.snd (P.third e) → P.face e = P.face d := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite P.Face
  choose rep hrep using P.face_surjective
  let w (f : P.Face) := weight P x y (rep f)
  have hw (d : G.Dart) : w (P.face d) = weight P x y d := by
    unfold w
    rcases (P.face_eq_iff _ _).mp (hrep (P.face d)) with h|h|h <;>
      simp only [h,weight_rot]
  have hs := face_winding hg w hw
  have neg : w (P.face P.outside) = -1 := by
    have ht : P.third P.outside = c := P.outside_rot
    have hn : ¬ (0 < side x y a b ∧ 0 < side x y b c ∧ 0 < side x y c a) :=
      fun h => hi.1.not_gt h.1
    rw [hw,weight,ht,outside_fst,outside_snd,index,ite_eq_right hn]
    exact ite_eq_left hi
  have hpos (f : P.Face) (ne : f ≠ P.face P.outside) :
      w f = if Covers x y (rep f).fst (rep f).snd (P.third (rep f)) then 1 else 0 := by
    let d := rep f
    have houter : ¬ P.Outer d.fst d.snd (P.third d) :=
      fun h => ne ((hrep f).symm.trans ((P.onOuter d).mpr h))
    have ha := (ho _ _ _ (P.third_face d)).2 houter
    rw [area_eq] at ha
    have no : ¬ (side x y d.fst d.snd < 0 ∧ side x y d.snd (P.third d) < 0 ∧
        side x y (P.third d) d.fst < 0) := by rintro ⟨u,v,z⟩; linarith
    unfold w weight index Covers
    rw [ite_eq_right no]
    split_ifs <;> rfl
  have he (f : P.Face) : w f =
      (if w f = 1 then 1 else 0) - (if f = P.face P.outside then 1 else 0) := by
    by_cases e : f = P.face P.outside
    · simp [e,neg]
    · rw [hpos _ e,ite_eq_right e]
      split <;> simp
  have sum := sum_congr (s₁ := univ) rfl (fun f _ => he f)
  rw [hs,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ _),sum_boole] at sum
  have one : (univ.filter fun f => w f = 1).card = 1 := by omega
  obtain ⟨f,hf⟩ := card_eq_one.mp one
  have hiff (g : P.Face) : w g = 1 ↔ g = f := by
    have e := congrArg (fun s : Finset P.Face => g ∈ s) hf
    simpa only [mem_filter,mem_univ,true_and,mem_singleton,eq_iff_iff] using e
  have wf := (hiff f).mpr rfl
  have ne : f ≠ P.face P.outside := fun h => by rw [h,neg] at wf; omega
  refine ⟨rep f,fun h => ne ((hrep f).symm.trans ((P.onOuter _).mpr h)),?_,?_⟩
  · rw [hpos _ ne] at wf
    split at wf
    · assumption
    · omega
  · intro e h
    rw [hrep,← hiff,hw]
    exact ite_eq_left h

theorem outer_open_iff {q : ℝ × ℝ} : q ∈ openTriangle x y a c b ↔
    Inside a b c (shift x q.1) (shift y q.2) := by
  unfold Inside openTriangle atSide
  simp only [Set.mem_ofPred_eq]
  rw [reverse _ _ c a,reverse _ _ b c,reverse _ _ a b,neg_pos,neg_pos,neg_pos]
  tauto

theorem outer_area (ho : Oriented P x y) : 0 < area x y a c b := by
  have h := (ho _ _ _ P.outer).1 (Or.inl ⟨rfl,rfl,rfl⟩)
  unfold area at *
  linarith

private theorem closed_union [Finite V] (P : PackingData G a b c) (x y : V → ℝ) :
    IsClosed {q | ∃ i j k, P.t i j k ∧ ¬ P.Outer i j k ∧ q ∈ triangle x y i j k} := by
  simp only [Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  apply isClosed_iUnion_of_finite
  intro k
  by_cases h : P.t i j k ∧ ¬ P.Outer i j k
  · simpa [h.1,h.2] using triangle_closed x y i j k
  · simp only [← and_assoc,h,false_and,Set.ofPred_false]
    exact isClosed_empty

end Sep
open PlanarHost.PackingData.Sep

/-- The closed triangular disk is exactly tiled by its closed inner faces.
The sign convention makes (a,b,c) clockwise, so its half-plane
description uses the reversed order (a,c,b). -/
theorem diskCover [Finite V] (P : PackingData G a b c) {x y : V → ℝ} (ho : Sep.Oriented P x y) :
    {q | ∃ i j k, P.t i j k ∧ ¬ P.Outer i j k ∧ q ∈ triangle x y i j k} =
      triangle x y a c b := by
  let := Fintype.ofFinite V
  apply Set.Subset.antisymm
  · rintro q ⟨i,j,k,ht,hn,hq⟩
    have hi : triangle x y i j k ⊆ triangle x y a c b := by
      apply fill ho ((ho i j k ht).2 hn) (triangle_closed _ _ _ _ _)
      intro z hz hg
      have hc : Covers (shift x z.1) (shift y z.2) i j k := hz
      exact strict_subset (outer_open_iff.mpr
        (inside_of_weight (ho.shifted z.1 z.2) hg (covers_weight ht hc)))
    exact hi hq
  · apply fill ho (outer_area ho) (closed_union P x y)
    intro z hz hg
    obtain ⟨d,hn,hw,_⟩ := unique_cover (ho.shifted z.1 z.2) hg (outer_open_iff.mp hz)
    exact ⟨d.fst,d.snd,P.third d,P.third_face d,hn,strict_subset hw⟩

/-- Distinct non-outer faces have disjoint topological interiors. -/
theorem disjointInteriors [Finite V] (P : PackingData G a b c) {x y : V → ℝ}
    (ho : Sep.Oriented P x y) (d e : G.Dart) (hd : ¬ P.Outer d.fst d.snd (P.third d))
    (he : ¬ P.Outer e.fst e.snd (P.third e)) (hne : P.face d ≠ P.face e) :
    Disjoint (interior (triangle x y d.fst d.snd (P.third d)))
      (interior (triangle x y e.fst e.snd (P.third e))) := by
  let := Fintype.ofFinite V
  rw [interior_triangle ((ho _ _ _ (P.third_face d)).2 hd),
      interior_triangle ((ho _ _ _ (P.third_face e)).2 he)]
  apply Set.disjoint_left.mpr
  intro q hq hq'
  have hU := (triangle_open x y d.fst d.snd (P.third d)).inter
    (triangle_open x y e.fst e.snd (P.third e))
  obtain ⟨z,⟨hz,hz'⟩,hg⟩ := (dense_regular ho).inter_open_nonempty _ hU ⟨q,hq,hq'⟩
  have h := ho.shifted z.1 z.2
  have i : Inside a b c (shift x z.1) (shift y z.2) :=
    inside_of_weight h hg (d:=d) (ite_eq_left hz)
  obtain ⟨_,_,_,hu⟩ := unique_cover h hg i
  exact hne ((hu d hz).trans (hu e hz').symm)

end
end PlanarHost.PackingData
