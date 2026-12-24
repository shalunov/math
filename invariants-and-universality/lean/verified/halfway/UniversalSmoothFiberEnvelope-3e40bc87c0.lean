module
public import PrintedLocallyFiniteModels
public import SharpRepairFrontierMaps
import all SharpRepairFrontierMaps
public import Mathlib.Topology.Maps.Proper.Basic
public import BookLookup
public import Mathlib.Topology.Algebra.MulAction

@[expose] public section
set_option warningAsError true
open Set Function MeasureTheory

namespace InvariantsUniversality.SmoothEnvelope

section

variable {G X D : Type*} [Group G] [MeasurableSpace G] [StandardBorelSpace G]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace D] [StandardBorelSpace D]
  [MulAction G X] [MulAction G D]

def orbital {A : Type*} [MulAction G A] (a b : A) : Prop := ∃ g : G, g • a = b

def relationDomain (π : D → X) : Set (D × X) :=
  {a | orbital (G := G) (π a.1) a.2}

def fiberDomain (π : D → X) (x : X) : Set D :=
  {d | orbital (G := G) (π d) x}

omit [MeasurableSpace G] [StandardBorelSpace G] in
theorem orbitEquivalence {A : Type*} [MulAction G A] : Equivalence (orbital (G := G) (A := A)) where
  refl a := ⟨1,one_smul _ _⟩
  symm := by
    rintro a b ⟨g,rfl⟩
    exact ⟨g⁻¹,inv_smul_smul _ _⟩
  trans := by
    rintro a b c ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨h*g,mul_smul _ _ _⟩

omit [MeasurableSpace G] [StandardBorelSpace G] [StandardBorelSpace X] [StandardBorelSpace D] [MulAction G D] in
theorem measurableSet_relationDomain {π : D → X} (mπ : Measurable π)
    (mF : MeasurableSet {v : X × X | orbital (G := G) v.1 v.2}) :
    MeasurableSet (relationDomain (G := G) π) :=
  mF.preimage ((mπ.comp measurable_fst).prodMk measurable_snd)

omit [MeasurableSpace G] [StandardBorelSpace G] [StandardBorelSpace X] [StandardBorelSpace D] [MulAction G D] in
theorem measurableSet_fiberDomain {π : D → X} (mπ : Measurable π)
    (mF : MeasurableSet {v : X × X | orbital (G := G) v.1 v.2}) (x : X) :
    MeasurableSet (fiberDomain (G := G) π x) :=
  mF.preimage (mπ.prodMk measurable_const)

/-- When an actual equivariant projection is injective on each
orbit, selecting the unique lift of a specified related base
point requires no Borel choice of a transporter group element. -/
theorem exists_measurable_unique_orbit_lift
    (π : D → X) (mπ : Measurable π)
    (mG : Measurable (fun p : G × D => p.1 • p.2))
    (mF : MeasurableSet {v : X × X | orbital (G := G) v.1 v.2})
    (equivariant : ∀ (g : G) (d : D), π (g • d) = g • π d)
    (unique : ∀ (d e f : D), orbital (G := G) d e → orbital (G := G) d f → π e = π f → e = f) :
    ∃ lift : relationDomain (G := G) π → D, Measurable lift ∧
      ∀ w, orbital (G := G) w.val.1 (lift w) ∧ π (lift w) = w.val.2 := by
  classical
  let R := relationDomain (G := G) π
  let : StandardBorelSpace R := (measurableSet_relationDomain mπ mF).standardBorel
  let := upgradeStandardBorel R
  let S (a : R) (d : D) := orbital (G := G) a.val.1 d ∧ π d = a.val.2
  have hEx (a : R) : ∃ d, S a d := by
    obtain ⟨g,hg⟩ := a.property
    exact ⟨g • a.val.1,⟨g,rfl⟩,(equivariant g _).trans hg⟩
  choose lift hl using hEx
  have hUni (a : R) (d : D) (hd : S a d) : d = lift a :=
    unique a.val.1 d (lift a) hd.1 (hl a).1 (hd.2.trans (hl a).2.symm)
  refine ⟨lift,?_ ,hl⟩
  intro U mU
  let z (w : R × G) : D := w.2 • w.1.val.1
  have mz : Measurable z := mG.comp (measurable_snd.prodMk
    (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)))
  have H (V : Set D) (mV : MeasurableSet V) : AnalyticSet (lift ⁻¹' V) := by
    let W : Set (R × G) := {w | π (z w) = w.1.val.2 ∧ z w ∈ V}
    have mW : MeasurableSet W :=
      (measurableSet_eq_fun (mπ.comp mz)
        (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))).inter (mz mV)
    have hW : Prod.fst '' W = lift ⁻¹' V := by
      ext a
      constructor
      · rintro ⟨⟨b,g⟩,⟨hg,hv⟩,rfl⟩
        change lift b ∈ V
        rw [← hUni b (z (b,g)) ⟨⟨g,rfl⟩,hg⟩]
        exact hv
      · intro ha
        obtain ⟨g,hg⟩ := (hl a).1
        exact ⟨(a,g),by
          change π (g • a.val.1) = a.val.2 ∧ g • a.val.1 ∈ V
          rw [hg]
          exact ⟨(hl a).2,ha⟩,rfl⟩
    exact hW ▸ mW.analyticSet_image measurable_fst
  apply (H U mU).measurableSet_of_compl
  rw [← preimage_compl]
  exact H Uᶜ mU.compl

/-- An everywhere class-bijective equivariant Borel projection to
a Borel base orbit relation automatically has a Borel orbit
relation and smooth whole base-class fibers. -/
theorem borel_and_smooth_fibers_of_class_bijective_projection
    (π : D → X) (mπ : Measurable π)
    (mG : Measurable (fun p : G × D => p.1 • p.2))
    (mF : MeasurableSet {v : X × X | orbital (G := G) v.1 v.2})
    (equivariant : ∀ (g : G) (d : D), π (g • d) = g • π d)
    (unique : ∀ (d e f : D), orbital (G := G) d e → orbital (G := G) d f → π e = π f → e = f) :
    MeasurableSet {v : D × D | orbital (G := G) v.1 v.2} ∧
      ∀ x, ∃ c : fiberDomain (G := G) π x → D, Measurable c ∧
        ∀ a b, c a = c b ↔ orbital (G := G) a.val b.val := by
  obtain ⟨lift,ml,hl⟩ := exists_measurable_unique_orbit_lift π mπ mG mF equivariant unique
  refine ⟨?_,?_⟩
  · let R : Set (D × D) := {v | orbital (G := G) (π v.1) (π v.2)}
    have mR : MeasurableSet R := mF.preimage ((mπ.comp measurable_fst).prodMk (mπ.comp measurable_snd))
    let e (p : R) : relationDomain (G := G) π := ⟨(p.val.1,π p.val.2),p.property⟩
    have me : Measurable e := ((measurable_fst.prodMk (mπ.comp measurable_snd)).comp
      measurable_subtype_coe).subtype_mk
    let A : Set R := {p | lift (e p) = p.val.2}
    have mA : MeasurableSet A :=
      measurableSet_eq_fun (ml.comp me) (measurable_snd.comp measurable_subtype_coe)
    have hA : Subtype.val '' A = {v : D × D | orbital (G := G) v.1 v.2} := by
      ext ⟨d,b⟩
      constructor
      · rintro ⟨p,hp,he⟩
        have h := (hl (e p)).1
        change orbital (G := G) p.val.1 (lift (e p)) at h
        change lift (e p) = p.val.2 at hp
        rwa [hp,congrArg Prod.fst he,congrArg Prod.snd he] at h
      · rintro ⟨g,hg⟩
        have h : (d,b) ∈ R := ⟨g,(equivariant g d).symm.trans (congrArg π hg)⟩
        let p : R := ⟨(d,b),h⟩
        exact ⟨p,unique d (lift (e p)) b (hl (e p)).1 ⟨g,hg⟩ (hl (e p)).2,rfl⟩
    exact hA ▸ (MeasurableEmbedding.subtype_coe mR).measurableSet_image.2 mA
  · intro x
    let e (p : fiberDomain (G := G) π x) : relationDomain (G := G) π :=
      ⟨(p.val,x),p.property⟩
    have me : Measurable e := (measurable_subtype_coe.prodMk measurable_const).subtype_mk
    refine ⟨lift ∘ e,ml.comp me,fun a b => ⟨?_,?_⟩⟩
    · intro h
      change lift (e a) = lift (e b) at h
      have hb := (hl (e b)).1
      rw [← h] at hb
      exact orbitEquivalence.trans (hl (e a)).1 (orbitEquivalence.symm hb)
    · intro h
      exact unique a.val _ _ (hl (e a)).1 (orbitEquivalence.trans h (hl (e b)).1)
        ((hl (e a)).2.trans (hl (e b)).2.symm)

end

end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.exists_measurable_unique_orbit_lift
#print axioms InvariantsUniversality.SmoothEnvelope.borel_and_smooth_fibers_of_class_bijective_projection


open Function Set Filter Topology MeasureTheory MeasurableSpace
namespace InvariantsUniversality.Transport.Reconstruct
set_option maxHeartbeats 3200000 in
/-- Closed-set choice from joint open-hit tests; the result agrees
on identical closed fibres, irrespective of their input names. -/
theorem measurable_canonical_closed_choice {T P : Type*} [MeasurableSpace T]
    [MetricSpace P] [CompleteSpace P] [SecondCountableTopology P] [Nonempty P]
    [MeasurableSpace P] [BorelSpace P]
    (F : T→Set P) (cF : ∀ x,IsClosed (F x)) (nF : ∀ x,(F x).Nonempty)
    (mF : ∀ (U : Set P),IsOpen U → MeasurableSet {x | (F x ∩ U).Nonempty}) :
    ∃ c : T→P, Measurable c ∧ (∀ x,c x∈F x) ∧
      ∀ x y,F x=F y → c x=c y := by
  classical
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq P
  let r (n : ℕ) : ℝ := (1/2)^n
  have rp (n : ℕ) : 0<r n := pow_pos (by norm_num) _
  have rn (n : ℕ) : r (n+1)≤r n := by
    change ((1/2:ℝ)^(n+1))≤(1/2)^n
    rw [pow_succ]
    nlinarith [rp n]
  let Hit (n : ℕ) (x : T) (k : ℕ) := (F x ∩ Metric.ball (d k) (r n)).Nonempty
  have mh (n k : ℕ) : MeasurableSet {x | Hit n x k} := mF _ Metric.isOpen_ball
  have hnear (y : P) {ε : ℝ} (hε : 0<ε) : ∃ k,dist (d k) y<ε := by
    obtain ⟨z,hz,⟨k,rfl⟩⟩ := hd.inter_open_nonempty (Metric.ball y ε)
      Metric.isOpen_ball ⟨y,Metric.mem_ball_self hε⟩
    exact ⟨k,hz⟩
  have h0 (x : T) : ∃ k,Hit 0 x k := by
    obtain ⟨y,hy⟩ := nF x
    obtain ⟨k,hk⟩ := hnear y (rp 0)
    exact ⟨k,⟨y,hy,by exact Metric.mem_ball.2 (by rwa [dist_comm])⟩⟩
  let next (n : ℕ) (x : T) (j k : ℕ) :=
    Hit (n+1) x k ∧ dist (d k) (d j) < 2*r n
  have hex (n : ℕ) (x : T) (j : ℕ) (h : Hit n x j) : ∃ k,next n x j k := by
    obtain ⟨y,hy,hb⟩ := h
    obtain ⟨k,hk⟩ := hnear y (rp (n+1))
    refine ⟨k,⟨y,hy,Metric.mem_ball.2 (by rwa [dist_comm])⟩,?_⟩
    have hh := (dist_triangle (d k) y (d j))
    have hyj : dist y (d j)<r n := Metric.mem_ball.mp hb
    linarith [rn n]
  let pick (x : T) (n : ℕ) : {k : ℕ // Hit n x k} :=
    Nat.rec (motive := fun n => {k : ℕ // Hit n x k})
      ⟨Nat.find (h0 x),Nat.find_spec (h0 x)⟩
      (fun n t => ⟨Nat.find (hex n x t.val t.property),(Nat.find_spec (hex n x t.val t.property)).1⟩) n
  let j (n : ℕ) (x : T) : ℕ := (pick x n).val
  have j0 (x : T) : j 0 x=Nat.find (h0 x) := rfl
  have js (n : ℕ) (x : T) : j (n+1) x=Nat.find (hex n x (j n x) (pick x n).property) := rfl
  have mj (n : ℕ) : Measurable (j n) := by
    induction n with
    | zero =>
      rw [show j 0 = (fun x=>Nat.find (h0 x)) from funext j0]
      exact measurable_find h0 (mh 0)
    | succ n hn =>
      rw [show j (n+1) = (fun x=>Nat.find (hex n x (j n x) (pick x n).property)) from funext (js n)]
      apply measurable_find
      intro k
      have mD : Measurable (fun x => dist (d k) (d (j n x))) :=
        measurable_const.dist ((measurable_of_countable d).comp hn)
      exact (mh (n+1) k).inter (measurableSet_lt mD measurable_const)
  have jieq {x y : T} (h : F x=F y) (n : ℕ) : j n x=j n y := by
    induction n with
    | zero =>
      rw [j0,j0]
      apply Nat.find_congr'
      intro k
      dsimp [Hit]
      rw [h]
    | succ n hn =>
      rw [js,js]
      apply Nat.find_congr'
      intro k
      change ((F x ∩ Metric.ball (d k) (r (n+1))).Nonempty ∧ dist (d k) (d (j n x)) < 2*r n) ↔
        ((F y ∩ Metric.ball (d k) (r (n+1))).Nonempty ∧ dist (d k) (d (j n y)) < 2*r n)
      rw [h,hn]
  let u (x : T) (n : ℕ) := d (j n x)
  have uc (x : T) : CauchySeq (u x) := by
    apply cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
    intro n
    have e := (Nat.find_spec (hex n x (j n x) (pick x n).property)).2
    simpa only [u,js,dist_comm,r] using e.le
  let b (x : T) := limUnder atTop (u x)
  have hb (x : T) : Tendsto (u x) atTop (𝓝 (b x)) :=
    tendsto_nhds_limUnder ((cauchySeq_tendsto_of_complete (uc x)))
  refine ⟨b,measurable_of_tendsto_metrizable
    (fun n => (measurable_of_countable d).comp (mj n)) (tendsto_pi_nhds.2 hb),?_,?_⟩
  · intro x
    choose v hv vb using fun n => (pick x n).property
    have hV : Tendsto v atTop (𝓝 (b x)) := by
      apply tendsto_iff_dist_tendsto_zero.2
      have limr : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num)
      have limU : Tendsto (fun n => dist (u x n) (b x)) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 (hb x)
      have hh : Tendsto (fun n=>r n + dist (u x n) (b x)) atTop (𝓝 0) := by
        simpa only [zero_add] using limr.add limU
      exact squeeze_zero (fun _=>dist_nonneg) (fun n=>
        (dist_triangle _ (u x n) _).trans (add_le_add_left (Metric.mem_ball.1 (vb n)).le _)) hh
    exact (cF x).mem_of_tendsto hV (Eventually.of_forall hv)
  · intro x y h
    change limUnder atTop (u x)=limUnder atTop (u y)
    congr 1
    funext n
    exact congrArg d (jieq h n)

#print axioms measurable_canonical_closed_choice

end InvariantsUniversality.Transport.Reconstruct


open Set Filter MeasureTheory
open scoped Topology
namespace InvariantsUniversality.SmoothEnvelope
/-- Closed bounded-Lipschitz profiles in the full Tychonoff cube.
No completeness assumption on d is involved. -/
def LipschitzProfileSet {G : Type*} (d : G → G → ℝ) :
    Set (G → Set.Icc (0 : ℝ) 1) :=
  {f | ∀ x y, |(f y).val - (f x).val| ≤ d x y}

abbrev LipschitzProfile {G : Type*} (d : G → G → ℝ) := ↥(LipschitzProfileSet d)

theorem isClosed_lipschitzProfileSet {G : Type*} (d : G → G → ℝ) :
    IsClosed (LipschitzProfileSet d) := by
  rw [show LipschitzProfileSet d = ⋂ x : G, ⋂ y : G, {f | |(f y : ℝ) - (f x : ℝ)| ≤ d x y} by
    ext f; simp [LipschitzProfileSet]]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_le (((continuous_subtype_val.comp (continuous_apply y)).sub
      (continuous_subtype_val.comp (continuous_apply x))).abs) continuous_const

theorem compact_lipschitzProfile {G : Type*} (d : G → G → ℝ) :
    CompactSpace (LipschitzProfile d) :=
  isCompact_iff_compactSpace.1 (isClosed_lipschitzProfileSet d).isCompact

theorem continuous_lipschitzProfile_value {G : Type*} [TopologicalSpace G]
    {d : G → G → ℝ} (hBall : ∀ x ε, 0 < ε → {y | d x y < ε} ∈ 𝓝 x)
    (f : LipschitzProfile d) : Continuous (fun x => (f.val x).val) := by
  apply continuous_iff_continuousAt.2
  intro x
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hBall x ε hε] with y hy
  rw [Real.dist_eq]
  exact (f.property x y).trans_lt hy

/-- Compactness makes dense coordinate restriction an embedding.
There is no separate completion/extension theorem for the profile
coordinates. -/
theorem closedEmbedding_lipschitzProfile_denseEval {G : Type*} [TopologicalSpace G]
    {d : G → G → ℝ} (hBall : ∀ x ε, 0 < ε → {y | d x y < ε} ∈ 𝓝 x)
    {a : ℕ → G} (ha : DenseRange a) :
    Topology.IsClosedEmbedding (fun (f : LipschitzProfile d) (n : ℕ) => f.val (a n)) := by
  let D (f : LipschitzProfile d) (n : ℕ) := f.val (a n)
  have mD : Continuous D := continuous_pi fun n => (continuous_apply _).comp continuous_subtype_val
  have hInj : Function.Injective D := by
    intro f g h
    apply Subtype.ext
    funext x
    apply Subtype.ext
    have he := ha.equalizer (continuous_lipschitzProfile_value hBall f)
      (continuous_lipschitzProfile_value hBall g) (by
        funext i
        exact congrArg Subtype.val (congrFun h i))
    exact congrFun he x
  let hC := compact_lipschitzProfile d
  exact mD.isClosedEmbedding hInj

theorem polish_lipschitzProfile {G : Type*} [TopologicalSpace G]
    {d : G → G → ℝ} (hBall : ∀ x ε, 0 < ε → {y | d x y < ε} ∈ 𝓝 x)
    {a : ℕ → G} (ha : DenseRange a) : PolishSpace (LipschitzProfile d) :=
  (closedEmbedding_lipschitzProfile_denseEval hBall ha).polishSpace

theorem measurable_lipschitzProfile_of_dense_eval {G P : Type*} [TopologicalSpace G]
    [MeasurableSpace P] {d : G → G → ℝ}
    [MeasurableSpace (LipschitzProfile d)] [BorelSpace (LipschitzProfile d)]
    (hBall : ∀ x ε, 0 < ε → {y | d x y < ε} ∈ 𝓝 x)
    {a : ℕ → G} (ha : DenseRange a) {F : P → LipschitzProfile d}
    (mF : ∀ n, Measurable (fun p => (F p).val (a n))) : Measurable F :=
  ((closedEmbedding_lipschitzProfile_denseEval hBall ha).measurableEmbedding.measurable_comp_iff).1
    (Measurable.of_eval mF)

/-- The actual action on curves is precomposition by right
translation. This is a left action with no choice of representatives. -/
@[instance_reducible] def lipschitzProfileAction {G : Type*} [Group G] {d : G → G → ℝ}
    (hRight : ∀ x y a, d (x*a) (y*a) = d x y) : MulAction G (LipschitzProfile d) where
  smul a f := ⟨fun x => f.val (x*a),fun x y => hRight x y a ▸ f.property (x*a) (y*a)⟩
  one_smul f := by ext x; change ((f.val (x*1)).val) = (f.val x).val; rw [mul_one]
  mul_smul a b f := by
    ext x
    change ((f.val (x*(a*b))).val) = (f.val ((x*a)*b)).val
    rw [mul_assoc]

theorem continuous_lipschitzProfileAction {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {d : G → G → ℝ} (hBall : ∀ x ε, 0 < ε → {y | d x y < ε} ∈ 𝓝 x)
    (hRight : ∀ x y a, d (x*a) (y*a) = d x y) :
    let _I := lipschitzProfileAction hRight
    ContinuousSMul G (LipschitzProfile d) := by
  let I := lipschitzProfileAction hRight
  refine ⟨?_⟩
  let A (w : G × LipschitzProfile d) : LipschitzProfile d := w.1 • w.2
  change Continuous A
  apply Continuous.subtype_mk
  apply continuous_pi
  intro x
  apply Continuous.subtype_mk
  change Continuous (fun w : G × LipschitzProfile d => (w.2.val (x*w.1)).val)
  apply continuous_iff_continuousAt.2
  intro w
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hHalf : 0 < ε/2 := by linarith
  have hL : Continuous (fun v : G × LipschitzProfile d => x*v.1) :=
    continuous_const.mul continuous_fst
  have hOne : ∀ᶠ v in 𝓝 w, d (x*w.1) (x*v.1) < ε/2 :=
    hL.continuousAt.preimage_mem_nhds (hBall (x*w.1) (ε/2) hHalf)
  have hE : Continuous (fun v : G × LipschitzProfile d => (v.2.val (x*w.1)).val) :=
    continuous_subtype_val.comp ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd))
  have he := Metric.tendsto_nhds.1 (hE.continuousAt (x := w)) (ε/2) hHalf
  filter_upwards [hOne,he] with v hv he
  have hFirst : dist (v.2.val (x*v.1)).val (v.2.val (x*w.1)).val < ε/2 := by
    rw [Real.dist_eq]
    exact (v.2.property (x*w.1) (x*v.1)).trans_lt hv
  exact (dist_triangle _ (v.2.val (x*w.1)).val _).trans_lt
    ((add_lt_add hFirst he).trans_le (by linarith))

#print axioms compact_lipschitzProfile
#print axioms polish_lipschitzProfile
#print axioms continuous_lipschitzProfileAction
end InvariantsUniversality.SmoothEnvelope


open Set Function Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.SmoothEnvelope
open InvariantsUniversality.Transport.Transfer

structure ProfileMetric (G : Type*) [Group G] [TopologicalSpace G] where
  d : G → G → ℝ
  bounds : ∀ x y, 0 ≤ d x y ∧ d x y ≤ 1
  symmetric : ∀ x y, d x y = d y x
  separated : ∀ x y, d x y = 0 ↔ x = y
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  right : ∀ x y a, d (x*a) (y*a) = d x y
  ball : ∀ x r, 0 < r → {y | d x y < r} ∈ 𝓝 x
  localBall : ∀ x (U : Set G), U ∈ 𝓝 x → ∃ r, 0 < r ∧ {y | d x y < r} ⊆ U

theorem exists_profile_metric (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] : Nonempty (ProfileMetric G) := by
  obtain ⟨d,hB,hSym,hZero,hTri,hRight,hBall,hLocal⟩ := bounded_compatible_rightInvariant_distance (G := G)
  exact ⟨⟨d,hB,hSym,hZero,hTri,hRight,hBall,hLocal⟩⟩

section

variable {G : Type*} [Group G] [TopologicalSpace G] (m : ProfileMetric G)

/-- A closed carrier's literal pointwise distance function, including
the empty carrier as the constant one profile. -/
noncomputable def carrierProfile (F : Set G) : LipschitzProfile m.d := by
  refine ⟨fun x => ⟨distanceToCategoryCarrier m.d F x,distanceToCategoryCarrier_bound m.bounds F x⟩,?_⟩
  simp only [LipschitzProfileSet,Set.mem_ofPred_eq]
  exact abs_sub_distanceToCategoryCarrier_le (fun a b => (m.bounds a b).1) m.symmetric m.triangle F

noncomputable def categoryProfile (A : Set G) : LipschitzProfile m.d :=
  carrierProfile m (categoryCarrier A)

theorem carrierProfile_eq_iff {A B : Set G} (hA : IsClosed A) (hB : IsClosed B) :
    carrierProfile m A = carrierProfile m B ↔ A = B := by
  constructor
  · intro h
    ext g
    have he := congrArg (fun f : LipschitzProfile m.d => (f.val g).val) h
    change distanceToCategoryCarrier m.d A g = distanceToCategoryCarrier m.d B g at he
    rw [← zero_distanceToCategoryCarrier_iff m.bounds
      (fun x => (m.separated x x).2 rfl) m.localBall hA g,
      ← zero_distanceToCategoryCarrier_iff m.bounds
        (fun x => (m.separated x x).2 rfl) m.localBall hB g, he]
  · rintro rfl
    rfl

theorem categoryProfile_eq_iff_residual [BaireSpace G] {A B : Set G}
    (hA : BaireMeasurableSet A) (hB : BaireMeasurableSet B) :
    categoryProfile m A = categoryProfile m B ↔ A =ᶠ[residual G] B := by
  rw [categoryProfile,categoryProfile,carrierProfile_eq_iff m (isClosed_categoryCarrier _) (isClosed_categoryCarrier _)]
  constructor
  · intro h
    exact (categoryCarrier_recovers_baire_set hA).trans
      (h.symm ▸ (categoryCarrier_recovers_baire_set hB).symm)
  · intro h
    obtain ⟨O,hO,hAO⟩ := hA.residualEq_isOpen
    exact (categoryCarrier_eq_closure hO hAO).trans
      (categoryCarrier_eq_closure hO (h.symm.trans hAO)).symm

theorem categoryProfile_rightTranslate [IsTopologicalGroup G] (A : Set G) (a : G) :
    categoryProfile m ((Homeomorph.mulRight a⁻¹) '' A) =
      (lipschitzProfileAction m.right).smul a (categoryProfile m A) := by
  apply Subtype.ext
  funext g
  apply Subtype.ext
  change distanceToCategoryCarrier m.d (categoryCarrier ((Homeomorph.mulRight a⁻¹) '' A)) g =
    distanceToCategoryCarrier m.d (categoryCarrier A) (g*a)
  rw [categoryCarrier_image]
  exact distanceToCategoryCarrier_rightImage m.right _ g a

theorem measurable_categoryProfile {P : Type*}
    [MeasurableSpace P] [MeasurableSpace G] [BorelSpace G] [PolishSpace G]
    [MeasurableSpace (LipschitzProfile m.d)] [BorelSpace (LipschitzProfile m.d)]
    {R : Set (P × G)} (mR : MeasurableSet R) :
    Measurable (fun p => categoryProfile m (Prod.mk p ⁻¹' R)) := by
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  obtain ⟨B,hBc,_,hB⟩ := TopologicalSpace.exists_countable_basis G
  apply measurable_lipschitzProfile_of_dense_eval m.ball ha
  intro i
  exact (measurable_distanceToCategorySection hBc hB mR (fun x y => (m.bounds x y).1)
    m.triangle m.ball (fun x y => (m.bounds x y).2) (a i)).subtype_mk

end

end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.categoryProfile_eq_iff_residual
#print axioms InvariantsUniversality.SmoothEnvelope.categoryProfile_rightTranslate
#print axioms InvariantsUniversality.SmoothEnvelope.measurable_categoryProfile


open Set Function Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.SmoothEnvelope
open InvariantsUniversality.Transport.Transfer

section
variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]

abbrev ProfileArray (m : ProfileMetric G) := ℕ → LipschitzProfile m.d

def moveProfile (m : ProfileMetric G) (g : G) (r : ProfileArray m) : ProfileArray m :=
  fun k => (lipschitzProfileAction m.right).smul g (r k)

theorem moveProfile_one (m : ProfileMetric G) (r : ProfileArray m) :
    moveProfile m 1 r = r := by
  funext k
  let := lipschitzProfileAction m.right
  exact one_smul _ _

theorem moveProfile_mul (m : ProfileMetric G) (a b : G) (r : ProfileArray m) :
    moveProfile m (a*b) r = moveProfile m a (moveProfile m b r) := by
  funext k
  let := lipschitzProfileAction m.right
  exact mul_smul _ _ _

def profileEnvelopeSet (m : ProfileMetric G) : Set (X × ProfileArray m) :=
  {w | ∀ g : G, g • w.1 = w.1 → moveProfile m g w.2 = w.2}

abbrev ProfileEnvelope (m : ProfileMetric G) := profileEnvelopeSet (X := X) m

instance profileEnvelopeAction (m : ProfileMetric G) : MulAction G (ProfileEnvelope (X := X) m) where
  smul s w := ⟨(s • w.val.1,moveProfile m s w.val.2),by
    intro t ht
    change t • (s • w.val.1) = s • w.val.1 at ht
    have hq : (s⁻¹*t*s) • w.val.1 = w.val.1 := by
      rw [mul_smul,mul_smul,ht,inv_smul_smul]
    change moveProfile m t (moveProfile m s w.val.2) = moveProfile m s w.val.2
    rw [← moveProfile_mul]
    have h : t*s = s*(s⁻¹*t*s) := by simp [mul_assoc]
    rw [h,moveProfile_mul,w.property _ hq]⟩
  one_smul w := Subtype.ext (Prod.ext (one_smul _ _) (moveProfile_one _ _))
  mul_smul a b w := Subtype.ext (Prod.ext (mul_smul _ _ _) (moveProfile_mul _ _ _ _))

def profileBase (m : ProfileMetric G) (w : ProfileEnvelope (X := X) m) : X := w.val.1

theorem profileBase_equivariant (m : ProfileMetric G) (s : G) (w : ProfileEnvelope (X := X) m) :
    profileBase m (s • w) = s • profileBase m w := rfl

theorem profileBase_orbit_injective (m : ProfileMetric G)
    (d e f : ProfileEnvelope (X := X) m)
    (he : orbital (G := G) d e) (hf : orbital (G := G) d f)
    (h : profileBase m e = profileBase m f) : e = f := by
  obtain ⟨s,rfl⟩ := he
  obtain ⟨t,rfl⟩ := hf
  change s • d.val.1 = t • d.val.1 at h
  have hv : (t⁻¹*s) • d.val.1 = d.val.1 := by
    rw [mul_smul,h,inv_smul_smul]
  apply Subtype.ext
  refine Prod.ext h ?_
  change moveProfile m s d.val.2 = moveProfile m t d.val.2
  have hs : s = t*(t⁻¹*s) := by simp
  calc
    _ = moveProfile m (t*(t⁻¹*s)) d.val.2 := congrArg (fun g => moveProfile m g d.val.2) hs
    _ = _ := by rw [moveProfile_mul,d.property _ hv]

end

section

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]
  [PolishSpace G]
  (m : ProfileMetric G) [MeasurableSpace (LipschitzProfile m.d)] [BorelSpace (LipschitzProfile m.d)]

omit [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (LipschitzProfile m.d)] [BorelSpace (LipschitzProfile m.d)] in
theorem continuous_moveProfile : Continuous (fun p : G × ProfileArray m => moveProfile m p.1 p.2) := by
  let hAction := lipschitzProfileAction m.right
  let := continuous_lipschitzProfileAction m.ball m.right
  exact continuous_pi fun k => continuous_smul.comp (continuous_fst.prodMk ((continuous_apply k).comp continuous_snd))

/-- Dense sequences in the actual stabilizers are the only
everywhere Borel source information used to make this domain
Borel. The positive reduction uses no transporter selection. -/
theorem measurableSet_profileEnvelopeSet (e : X → ℕ → G)
    (me : ∀ k, Measurable (fun x => e x k))
    (he : ∀ x k, e x k • x = x)
    (hDense : ∀ x, {g : G | g • x = x} ⊆ closure (range (e x))) :
    MeasurableSet (profileEnvelopeSet (X := X) m) := by
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  let := polish_lipschitzProfile m.ball ha
  have hEq : profileEnvelopeSet (X := X) m = ⋂ k, {w | moveProfile m (e w.1 k) w.2 = w.2} := by
    ext w
    constructor
    · intro hw
      exact mem_iInter.2 (fun k => hw (e w.1 k) (he w.1 k))
    · intro hw g hg
      let S := {g : G | moveProfile m g w.2 = w.2}
      have hS : IsClosed S :=
        isClosed_eq ((continuous_moveProfile m).comp (continuous_id.prodMk continuous_const)) continuous_const
      have hR : range (e w.1) ⊆ S := by
        rintro _ ⟨k,rfl⟩
        exact mem_iInter.1 hw k
      exact hS.closure_subset_iff.2 hR (hDense w.1 hg)
  rw [hEq]
  refine MeasurableSet.iInter fun k => ?_
  have hh : Measurable (fun w : X × ProfileArray m => moveProfile m (e w.1 k) w.2) :=
    (continuous_moveProfile m).measurable.comp (((me k).comp measurable_fst).prodMk measurable_snd)
  exact measurableSet_eq_fun hh measurable_snd

theorem measurable_profileEnvelopeAction
    (mAct : Measurable (fun w : G × X => w.1 • w.2)) :
    Measurable (fun w : G × ProfileEnvelope (X := X) m => w.1 • w.2) := by
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  let := polish_lipschitzProfile m.ball ha
  have m₁ : Measurable (fun w : G × ProfileEnvelope (X := X) m => w.1 • w.2.val.1) :=
    mAct.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)))
  have m₂ : Measurable (fun w : G × ProfileEnvelope (X := X) m => moveProfile m w.1 w.2.val.2) :=
    (continuous_moveProfile m).measurable.comp (measurable_fst.prodMk
      (measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)))
  exact (m₁.prodMk m₂).subtype_mk

end

end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.profileBase_orbit_injective
#print axioms InvariantsUniversality.SmoothEnvelope.measurableSet_profileEnvelopeSet


open Set Function Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.SmoothEnvelope
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.HKLEmbedding InvariantsUniversality.AnchorLookup
open InvariantsUniversality.JPCube

section

variable {G X P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace P] [StandardBorelSpace P]
  (m : ProfileMetric G) [MeasurableSpace (LipschitzProfile m.d)] [BorelSpace (LipschitzProfile m.d)]

omit [PolishSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem mem_mulRight_inv_image_iff (s g : G) (B : Set G) :
    g ∈ (Homeomorph.mulRight s⁻¹) '' B ↔ g*s ∈ B := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    change w*s⁻¹*s ∈ B
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using hw
  · intro h
    exact ⟨g*s,h,by change g*s*s⁻¹ = g; simp [mul_assoc]⟩

/-- The same profile space accepts all Borel sources with separately
smooth whole compatible fibers. Neither a joint family of supplied
classifiers nor a global selecting group element is a premise. -/
theorem exists_reduction_into_own_profile_envelope
    (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (mF : MeasurableSet {v : X × X | orbital (G := G) v.1 v.2})
    (E : P → P → Prop) (hE : Equivalence E)
    (mE : MeasurableSet {v : P × P | E v.1 v.2})
    (h : P → X) (mh : Measurable h)
    (hHom : ∀ p q, E p q → orbital (G := G) (h p) (h q))
    (hsm : FiberSmooth {v : X × P | orbital (G := G) v.1 (h v.2)} E) :
    ∃ u : P → ProfileEnvelope (X := X) m, Measurable u ∧
      (∀ p, profileBase m (u p) = h p) ∧
      ∀ p q, E p q ↔ orbital (G := G) (u p) (u q) := by
  let A : Set (X × P) := {v | orbital (G := G) v.1 (h v.2)}
  have mA : MeasurableSet A := mF.preimage (measurable_fst.prodMk (mh.comp measurable_snd))
  obtain ⟨c,mc,hc⟩ := exists_anchored_classifier_of_smooth_fibers mA E hE mE hsm
  let anchor (w : P × G) : A := ⟨(w.2 • h w.1,w.1),⟨w.2⁻¹,inv_smul_smul _ _⟩⟩
  have ma : Measurable anchor := ((mAct.comp (measurable_snd.prodMk (mh.comp measurable_fst))).prodMk
    measurable_fst).subtype_mk
  let R (k : ℕ) : Set (P × G) := {w | c (anchor w) k = true}
  have mR (k : ℕ) : MeasurableSet (R k) :=
    measurableSet_eq_fun ((measurable_pi_apply k).comp (mc.comp ma)) measurable_const
  let B (p : P) (k : ℕ) := Prod.mk p ⁻¹' R k
  have mB (p : P) (k : ℕ) : BaireMeasurableSet (B p k) :=
    ((mR k).preimage measurable_prodMk_left).baireMeasurableSet
  let f (p : P) (k : ℕ) := categoryProfile m (B p k)
  have mf : Measurable f := Measurable.of_eval (fun k => measurable_categoryProfile m (mR k))
  have hShift (p q : P) (s : G) (hs : s • h p = h q) (he : E p q) (k : ℕ) :
      B q k = (Homeomorph.mulRight s⁻¹) '' B p k := by
    ext g
    rw [mem_mulRight_inv_image_iff]
    have hh : c (anchor (p,g*s)) = c (anchor (q,g)) :=
      (hc _ _).2 (show (g*s) • h p = g • h q ∧ E p q from ⟨by rw [mul_smul,hs],he⟩)
    change c (anchor (q,g)) k = true ↔ c (anchor (p,g*s)) k = true
    rw [hh]
  have hMove (p q : P) (s : G) (hs : s • h p = h q) (he : E p q) :
      moveProfile m s (f p) = f q := by
    funext k
    change (lipschitzProfileAction m.right).smul s (categoryProfile m (B p k)) = categoryProfile m (B q k)
    rw [hShift p q s hs he k,categoryProfile_rightTranslate]
  let u (p : P) : ProfileEnvelope (X := X) m :=
    ⟨(h p,f p),fun s hs => hMove p p s hs (hE.refl p)⟩
  refine ⟨u,(mh.prodMk mf).subtype_mk,(fun _ => rfl),fun p q => ⟨?_,?_⟩⟩
  · intro he
    obtain ⟨s,hs⟩ := hHom p q he
    exact ⟨s,Subtype.ext (Prod.ext hs (hMove p q s hs he))⟩
  · rintro ⟨s,hs⟩
    have hb : s • h p = h q := congrArg (profileBase m) hs
    have hF : moveProfile m s (f p) = f q :=
      congrArg (fun w : ProfileEnvelope (X := X) m => w.val.2) hs
    have hBit (k : ℕ) : ∀ᶠ g in residual G,
        c (anchor (p,g*s)) k = c (anchor (q,g)) k := by
      have hA : categoryProfile m ((Homeomorph.mulRight s⁻¹) '' B p k) = categoryProfile m (B q k) :=
        (categoryProfile_rightTranslate m (B p k) s).trans (congrFun hF k)
      have hBaire : BaireMeasurableSet ((Homeomorph.mulRight s⁻¹) '' B p k) := by
        rw [Homeomorph.image_eq_preimage_symm]
        exact (((mR k).preimage measurable_prodMk_left).preimage
          (Homeomorph.mulRight s⁻¹).symm.continuous.measurable).baireMeasurableSet
      have he := (categoryProfile_eq_iff_residual m hBaire (mB q k)).1 hA
      filter_upwards [eventuallyEqSet_iff.mp he] with g hg
      have hK : (c (anchor (p,g*s)) k = true) ↔ (c (anchor (q,g)) k = true) :=
        (mem_mulRight_inv_image_iff s g (B p k)).symm.trans hg
      exact Bool.eq_iff_iff.2 hK
    obtain ⟨g,hg⟩ := (dense_of_mem_residual ((eventually_countable_forall.2 hBit : ∀ᶠ g in residual G,
      ∀ k, c (anchor (p,g*s)) k = c (anchor (q,g)) k))).nonempty
    exact ((hc _ _).1 (funext hg)).2

end

end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.exists_reduction_into_own_profile_envelope


open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.SmoothEnvelope
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Reconstruct (measurable_canonical_closed_choice)

section

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

/-- Closedness is automatic for Borel actions; there is deliberately
no claim that raw open-hit tests are measurable from this alone. -/
theorem stabilizers_closed_of_borel_action
    (mAct : Measurable (fun w : G × X => w.1 • w.2)) :
    ∀ x : X, IsClosed {g : G | g • x = x} := by
  obtain ⟨M⟩ := borel_action_compact_continuous_realization mAct
  let : TopologicalSpace M.Space := M.topology
  let : PolishSpace M.Space := M.polish
  let : MeasurableSpace M.Space := borel M.Space
  let : MulAction G M.Space := M.action
  let : ContinuousSMul G M.Space := M.continuousAction
  intro x
  have he : {g : G | g • x = x} = {g : G | g • M.embed x = M.embed x} := by
    ext g
    change (g • x = x) ↔ M.action.smul g (M.embed x) = M.embed x
    rw [← M.equivariant]
    exact M.embedding.injective.eq_iff.symm
  rw [he]
  exact isClosed_eq (continuous_id.smul continuous_const) continuous_const

/-- From actual Borel open-hit tests, obtain a dense Borel
selector bank in each actual closed stabilizer. A selector into
an open slice works in that Polish subspace, avoiding a false
claim about closed-ball intersections. -/
theorem dense_stabilizer_bank_from_open_hits
    (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (hHit : ∀ U : Set G, IsOpen U →
      MeasurableSet {x : X | ({g : G | g • x = x} ∩ U).Nonempty}) :
    ∃ e : X → ℕ → G, (∀ k, Measurable (fun x => e x k)) ∧
      (∀ x k, e x k • x = x) ∧ ∀ x, {g : G | g • x = x} ⊆ closure (range (e x)) := by
  classical
  have hC := stabilizers_closed_of_borel_action mAct
  obtain ⟨B,hBc,hBempty,hB⟩ := exists_countable_basis G
  let ι := {V : Set G // V ∈ B}
  let : Countable ι := hBc.to_subtype
  let : Nonempty ι := by
    obtain ⟨U,hU,_,_⟩ := hB.mem_nhds_iff.1 (isOpen_univ.mem_nhds (Set.mem_univ (1 : G)))
    exact ⟨⟨U,hU⟩⟩
  obtain ⟨b,hb⟩ := exists_surjective_nat ι
  have chooseIn (j : ι) : ∃ e : X → G, Measurable e ∧ (∀ x,e x • x = x) ∧
      ∀ x, ({g : G | g • x = x} ∩ j.val).Nonempty → e x ∈ j.val := by
    let U := j.val
    have oU : IsOpen U := hB.isOpen j.property
    let : PolishSpace U := oU.polishSpace
    let := upgradeIsCompletelyMetrizable U
    let : Nonempty U := Set.nonempty_coe_sort.2 (show U.Nonempty from nonempty_iff_ne_empty.2
      (fun h => hBempty (h ▸ j.property)))
    let T : Set X := {x | ({g : G | g • x = x} ∩ U).Nonempty}
    have mT := hHit U oU
    let F (w : T) : Set U := {g | g.val • w.val = w.val}
    have hFU (w : T) : (F w).Nonempty := by
      obtain ⟨g,hg,hU⟩ := w.property
      exact ⟨⟨g,hU⟩,hg⟩
    have hFC (w : T) : IsClosed (F w) := (hC w.val).preimage continuous_subtype_val
    have hTest (V : Set U) (oV : IsOpen V) : MeasurableSet {w : T | (F w ∩ V).Nonempty} := by
      have h := (hHit (Subtype.val '' V) (oU.isOpenMap_subtype_val V oV)).preimage
        (measurable_subtype_coe : Measurable (fun x : T => x.val))
      convert h using 1
      ext w
      constructor
      · rintro ⟨g,hg,hV⟩
        exact ⟨g.val,hg,⟨g,hV,rfl⟩⟩
      · rintro ⟨_,hg,⟨g,hV,rfl⟩⟩
        exact ⟨g,hg,hV⟩
    obtain ⟨c,mc,hc,_⟩ := measurable_canonical_closed_choice F hFC hFU hTest
    let e (x : X) : G := if h : x ∈ T then (c ⟨x,h⟩).val else 1
    have me : Measurable e := Measurable.dite (measurable_subtype_coe.comp mc) measurable_const mT
    refine ⟨e,me,?_,?_⟩
    · intro x
      by_cases hx : x ∈ T
      · simp only [e,dite_eq_left hx]
        exact hc ⟨x,hx⟩
      · simp only [e,dite_eq_right hx,one_smul]
    · intro x hx
      have h : x ∈ T := hx
      simp only [e,dite_eq_left h]
      exact (c ⟨x,h⟩).property
  choose e me he hInto using chooseIn
  let d (x : X) (n : ℕ) := e (b n) x
  refine ⟨d,(fun k => me (b k)),(fun x k => he (b k) x),?_⟩
  intro x g hg
  apply mem_closure_iff.2
  intro U oU hgU
  obtain ⟨V,hV,hgV,hVU⟩ := hB.mem_nhds_iff.1 (oU.mem_nhds hgU)
  obtain ⟨n,hn⟩ := hb ⟨V,hV⟩
  refine ⟨d x n,hVU ?_,mem_range_self n⟩
  change e (b n) x ∈ V
  rw [hn]
  exact hInto ⟨V,hV⟩ x ⟨g,hg,hgV⟩

end

end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.dense_stabilizer_bank_from_open_hits


open Set Function Filter MeasureTheory
open scoped Topology
namespace InvariantsUniversality.SmoothEnvelope
open InvariantsUniversality.Transport.Transfer InvariantsUniversality.AnchorLookup

universe w

section
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G X] [MeasurableSpace X] [StandardBorelSpace X]

/-- Exact orbit-lift envelope once the Becker–Kechris stabilizer
open-hit conclusion is available. The remaining global source
obligation is just those tests, not Borel group-element choice. -/
theorem universal_smooth_fiber_envelope_of_stabilizer_hits
    (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (mF : MeasurableSet {v : X × X | orbital (G := G) v.1 v.2})
    (hHit : ∀ U : Set G, IsOpen U →
      MeasurableSet {x : X | ({g : G | g • x = x} ∩ U).Nonempty}) :
    ∃ m : ProfileMetric G,
      letI : MeasurableSpace (LipschitzProfile m.d) := borel _
      let D := ProfileEnvelope (X := X) m
      MeasurableSet (profileEnvelopeSet (X := X) m) ∧
      Measurable (fun w : G × D => w.1 • w.2) ∧
      Measurable (profileBase m : D → X) ∧
      MeasurableSet {v : D × D | orbital (G := G) v.1 v.2} ∧
      (∀ d : D, ∀ y, orbital (G := G) (profileBase m d) y →
        ∃! e : D, orbital (G := G) d e ∧ profileBase m e = y) ∧
      ∀ {P : Type w} [MeasurableSpace P] [StandardBorelSpace P]
        (E : P → P → Prop), Equivalence E → MeasurableSet {v : P × P | E v.1 v.2} →
        ∀ (h : P → X), Measurable h → (∀ p q, E p q → orbital (G := G) (h p) (h q)) →
        (FiberSmooth {v : X × P | orbital (G := G) v.1 (h v.2)} E ↔
          ∃ u : P → D, Measurable u ∧ (∀ p, profileBase m (u p) = h p) ∧
            ∀ p q, E p q ↔ orbital (G := G) (u p) (u q)) := by
  obtain ⟨m⟩ := exists_profile_metric G
  refine ⟨m,?_⟩
  let : MeasurableSpace (LipschitzProfile m.d) := borel _
  let : BorelSpace (LipschitzProfile m.d) := ⟨rfl⟩
  let D := ProfileEnvelope (X := X) m
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  let := polish_lipschitzProfile m.ball ha
  obtain ⟨e,me,he,hd⟩ := dense_stabilizer_bank_from_open_hits mAct hHit
  have mD := measurableSet_profileEnvelopeSet m e me he hd
  let : StandardBorelSpace D := mD.standardBorel
  have mG := measurable_profileEnvelopeAction m mAct
  have mπ : Measurable (profileBase m : D → X) := measurable_fst.comp measurable_subtype_coe
  obtain ⟨mOrb,hFib⟩ := borel_and_smooth_fibers_of_class_bijective_projection
    (profileBase m) mπ mG mF (profileBase_equivariant m) (profileBase_orbit_injective m)
  refine ⟨mD,mG,mπ,mOrb,?_,?_⟩
  · rintro d y ⟨g,rfl⟩
    refine ⟨g • d,⟨⟨g,rfl⟩,profileBase_equivariant m g d⟩,?_⟩
    intro z hz
    exact profileBase_orbit_injective m d _ _ hz.1 ⟨g,rfl⟩
      (hz.2.trans (profileBase_equivariant m g d).symm)
  · intro P mP stdP E hE mE h mh hHom
    constructor
    · exact exists_reduction_into_own_profile_envelope m mAct mF E hE mE h mh hHom
    · rintro ⟨u,mu,hu,hr⟩ y
      obtain ⟨c,mc,hc⟩ := hFib y
      let k (p : Fiber {v : X × P | orbital (G := G) v.1 (h v.2)} y) :
          fiberDomain (G := G) (profileBase m) y :=
        ⟨u p.val,by
          change orbital (G := G) (profileBase m (u p.val)) y
          rw [hu]
          exact orbitEquivalence.symm p.property⟩
      have mk : Measurable k := (mu.comp measurable_subtype_coe).subtype_mk
      refine ⟨MeasurableSpace.mapNatBool D ∘ c ∘ k,?_,?_⟩
      · exact (MeasurableSpace.measurable_mapNatBool D).comp (mc.comp mk)
      · intro a b
        exact ((MeasurableSpace.injective_mapNatBool D).eq_iff).trans
          ((hc (k a) (k b)).trans (hr a.val b.val).symm)

end

end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.universal_smooth_fiber_envelope_of_stabilizer_hits


open Set Function MeasureTheory TopologicalSpace
namespace InvariantsUniversality.SmoothEnvelope
open InvariantsUniversality.Transport.Transfer

section
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

omit [IsTopologicalGroup G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [StandardBorelSpace X] in
/-- The injective value-diagram action uses this free-action branch;
there is no Becker–Kechris stabilizer theorem to supply there. -/
theorem measurable_stabilizer_hits_of_free
    (hFree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    ∀ U : Set G, IsOpen U →
      MeasurableSet {x : X | ({g : G | g • x = x} ∩ U).Nonempty} := by
  intro U _
  classical
  have hEq : {x : X | ({g : G | g • x = x} ∩ U).Nonempty} = if (1 : G) ∈ U then univ else ∅ := by
    ext x
    by_cases hu : (1 : G) ∈ U
    · simp only [ite_eq_left hu,mem_univ,iff_true]
      exact ⟨1,one_smul _ _,hu⟩
    · simp only [ite_eq_right hu,mem_empty_iff_false,iff_false]
      rintro ⟨g,hg,hgU⟩
      exact hu (hFree g x hg ▸ hgU)
  rw [hEq]
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

/-- Every open subset of a second-countable Hausdorff σ-compact
space is σ-compact, by its relatively open pieces in compact shells. -/
theorem open_sigmaCompact {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [SigmaCompactSpace S] {U : Set S} (oU : IsOpen U) :
    IsSigmaCompact U := by
  obtain ⟨K,hK,hcov⟩ := SigmaCompactSpace.exists_compact_covering (X := S)
  have hi (n : ℕ) : IsSigmaCompact (U ∩ K n) := by
    let V : Set (K n) := Subtype.val ⁻¹' U
    have oV : IsOpen V := oU.preimage continuous_subtype_val
    let : CompactSpace (K n) := isCompact_iff_compactSpace.1 (hK n)
    let : LocallyCompactSpace V := oV.locallyCompactSpace
    have hs : IsSigmaCompact V := isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
    have he : Subtype.val '' V = U ∩ K n := by
      ext x
      constructor
      · rintro ⟨a,ha,he⟩
        change a.val ∈ U at ha
        exact ⟨he ▸ ha,he ▸ a.property⟩
      · rintro ⟨hu,hk⟩
        exact ⟨⟨x,hk⟩,hu,rfl⟩
    exact he ▸ hs.image continuous_subtype_val
  have he : (⋃ n, U ∩ K n) = U := by rw [← inter_iUnion,hcov,inter_univ]
  exact he ▸ isSigmaCompact_iUnion _ hi

/-- On σ-compact Polish groups no general Becker–Kechris result
is needed: a compact shell's stabilizer hit is closed in the
continuous ambient model. Countably many shells cover each open. -/
theorem measurable_stabilizer_hits_sigmaCompact [SigmaCompactSpace G]
    (mAct : Measurable (fun w : G × X => w.1 • w.2)) :
    ∀ U : Set G, IsOpen U →
      MeasurableSet {x : X | ({g : G | g • x = x} ∩ U).Nonempty} := by
  obtain ⟨M⟩ := borel_action_compact_continuous_realization mAct
  let : TopologicalSpace M.Space := M.topology
  let : PolishSpace M.Space := M.polish
  let : MeasurableSpace M.Space := borel M.Space
  let : BorelSpace M.Space := ⟨rfl⟩
  let : MulAction G M.Space := M.action
  let : ContinuousSMul G M.Space := M.continuousAction
  intro U oU
  obtain ⟨C,hC,hU⟩ := open_sigmaCompact oU
  let H (j : ℕ) : Set M.Space := {x | ∃ g : C j, g.val • x = x}
  have hClosed (j : ℕ) : IsClosed (H j) := by
    let : CompactSpace (C j) := isCompact_iff_compactSpace.1 (hC j)
    let R : Set ((C j) × M.Space) := {v | v.1.val • v.2 = v.2}
    have hR : IsClosed R := isClosed_eq
      ((continuous_subtype_val.comp continuous_fst).smul continuous_snd) continuous_snd
    have he : Prod.snd '' R = H j := by
      ext x
      constructor
      · rintro ⟨⟨g,y⟩,hg,he⟩
        change y = x at he
        subst y
        exact ⟨g,hg⟩
      · rintro ⟨g,hg⟩
        exact ⟨(g,x),hg,rfl⟩
    exact he ▸ isClosedMap_snd_of_compactSpace _ hR
  have he : {x : X | ({g : G | g • x = x} ∩ U).Nonempty} = M.embed ⁻¹' ⋃ j, H j := by
    ext x
    constructor
    · rintro ⟨g,hg,hgU⟩
      rw [← hU] at hgU
      obtain ⟨n,hn⟩ := mem_iUnion.1 hgU
      refine mem_iUnion.2 ⟨n,⟨⟨g,hn⟩,?_⟩⟩
      change M.action.smul g (M.embed x) = M.embed x
      rw [← M.equivariant,hg]
    · intro hx
      obtain ⟨j,⟨g,hg⟩⟩ := mem_iUnion.1 hx
      refine ⟨g.val,?_,hU ▸ mem_iUnion.2 ⟨j,g.property⟩⟩
      apply M.embedding.injective
      rw [M.equivariant]
      exact hg
  rw [he]
  exact M.embedding.measurable (MeasurableSet.iUnion fun j => (hClosed j).measurableSet)

end

end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.measurable_stabilizer_hits_of_free
#print axioms InvariantsUniversality.SmoothEnvelope.measurable_stabilizer_hits_sigmaCompact


open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.SmoothEnvelope
open InvariantsUniversality.Transport.Reconstruct (measurable_canonical_closed_choice)

section

variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- Fixed-base local orbit images are Borel even when the total
orbit equivalence need not be Borel. Equal-output cosets at this
one point have open joint hit tests; select on these actual
cosets before using Lusin–Souslin. -/
theorem measurable_local_orbit_image (x : Y) {U : Set G} (oU : IsOpen U) :
    MeasurableSet ((fun g : G => g • x) '' U) := by
  classical
  let := upgradeIsCompletelyMetrizable G
  let φ (g : G) := g • x
  have cφ : Continuous φ := continuous_id.smul continuous_const
  let C (g : G) := {h : G | φ h = φ g}
  have hClosed (g : G) : IsClosed (C g) := isClosed_eq cφ continuous_const
  have nC (g : G) : (C g).Nonempty := ⟨g,rfl⟩
  have oHit (V : Set G) (oV : IsOpen V) : IsOpen {g | (C g ∩ V).Nonempty} := by
    rw [show {g | (C g ∩ V).Nonempty} =
        ⋃ a : {a : G // a • x = x}, (fun g => g*a.val) ⁻¹' V by
      ext g
      constructor
      · rintro ⟨h,hh,hV⟩
        let a := g⁻¹*h
        have hA : a • x = x := by
          change (g⁻¹*h) • x = x
          change h • x = g • x at hh
          rw [mul_smul,hh,inv_smul_smul]
        refine mem_iUnion.2 ⟨⟨a,hA⟩,?_⟩
        change g*(g⁻¹*h) ∈ V
        simpa only [← mul_assoc,mul_inv_cancel,one_mul] using hV
      · intro hg
        obtain ⟨a,ha⟩ := mem_iUnion.1 hg
        exact ⟨g*a.val,by change (g*a.val) • x = g • x; rw [mul_smul,a.property],ha⟩]
    exact isOpen_iUnion fun a => oV.preimage (continuous_id.mul continuous_const)
  obtain ⟨c,mc,hc,hCanon⟩ := measurable_canonical_closed_choice C hClosed nC
    (fun V oV => (oHit V oV).measurableSet)
  have hcφ (g : G) : φ (c g) = φ g := hc g
  have eqC {g h : G} (hh : φ g = φ h) : C g = C h := by
    ext t
    change φ t = φ g ↔ φ t = φ h
    rw [hh]
  let D : Set G := {g | c g = g ∧ (C g ∩ U).Nonempty}
  have mD : MeasurableSet D := (measurableSet_eq_fun mc measurable_id).inter (oHit U oU).measurableSet
  let : StandardBorelSpace D := mD.standardBorel
  let ψ := φ ∘ (Subtype.val : D → G)
  have injψ : Injective ψ := by
    intro g h he
    apply Subtype.ext
    have ht := hCanon g.val h.val (eqC he)
    change c g.val = c h.val at ht
    exact g.property.1.symm.trans (ht.trans h.property.1)
  have hRange : range ψ = φ '' U := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨h,hh,hU⟩ := g.property.2
      exact ⟨h,hU,hh⟩
    · rintro ⟨g,hg,rfl⟩
      have he := eqC (hcφ g)
      let t : D := ⟨c g,hCanon (c g) g he,he.symm ▸ ⟨g,rfl,hg⟩⟩
      exact ⟨t,hcφ g⟩
  change MeasurableSet (φ '' U)
  rw [← hRange]
  exact ((cφ.measurable.comp measurable_subtype_coe).measurableEmbedding injψ).measurableSet_range

end

end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.measurable_local_orbit_image


open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology Pointwise
namespace InvariantsUniversality.SmoothEnvelope

section
variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y] [ContinuousSMul G Y]

omit [PolishSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem group_open_pair_to_open {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, a⁻¹*b ∈ U := by
  obtain ⟨W,oW,w₁,hW⟩ := exists_open_nhds_one_mul_subset hU
  refine ⟨W ∩ (fun g => g⁻¹) ⁻¹' W,oW.inter (oW.preimage continuous_inv),?_ ,?_⟩
  · exact ⟨w₁,by simpa using w₁⟩
  · rintro a ⟨_,ha⟩ b ⟨hb,_⟩
    exact hW (mul_mem_mul ha hb)

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y] [BorelSpace Y] in
theorem nonmeagre_local_orbit_of_transitive
    (hTrans : ∀ x y : Y, orbital (G := G) x y)
    (x : Y) {U : Set G} (oU : IsOpen U) (neU : U.Nonempty) :
    ¬ IsMeagre ((fun g : G => g • x) '' U) := by
  obtain ⟨d,hd⟩ := exists_dense_seq G
  obtain ⟨u,hu⟩ := neU
  let A := (fun g : G => g • x) '' U
  have hCover : univ ⊆ ⋃ n, (Homeomorph.smul (d n) : Y ≃ₜ Y) '' A := by
    intro y _
    obtain ⟨g,rfl⟩ := hTrans x y
    let B := (fun a : G => a⁻¹*g) ⁻¹' U
    have oB : IsOpen B := oU.preimage (continuous_inv.mul continuous_const)
    have neB : B.Nonempty := ⟨g*u⁻¹,by
      change (g*u⁻¹)⁻¹*g ∈ U
      simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] using hu⟩
    obtain ⟨a,ha,⟨n,rfl⟩⟩ := hd.inter_open_nonempty B oB neB
    refine mem_iUnion.2 ⟨n,⟨((d n)⁻¹*g) • x,⟨(d n)⁻¹*g,ha,rfl⟩,?_⟩⟩
    change d n • (((d n)⁻¹*g) • x) = g • x
    rw [← mul_smul,(mul_assoc (d n) ((d n)⁻¹) g).symm,mul_inv_cancel,one_mul]
  intro hm
  have all := isMeagre_iUnion (fun n => ((Homeomorph.smul (d n) : Y ≃ₜ Y).isInducing.isMeagre_image hm))
  exact not_isMeagre_of_isOpen isOpen_univ ⟨x,mem_univ x⟩ (all.mono hCover)

/-- Effros open mapping theorem at transitive Polish action scope.
In contrast to the existing σ-compact version, no σ-compactness
of the acting group and no closedness of local images is assumed. -/
theorem isOpenMap_orbit_of_transitive_polish (hTrans : ∀ x y : Y, orbital (G := G) x y)
    (x : Y) : IsOpenMap (fun g : G => g • x) := by
  have hAt (y : Y) {U : Set G} (oU : IsOpen U) (u₁ : (1 : G) ∈ U) :
      ((fun g : G => g • y) '' U) ∈ 𝓝 y := by
    obtain ⟨V,oV,v₁,hV⟩ := group_open_pair_to_open (oU.mem_nhds u₁)
    obtain ⟨A,oA,a₁,hA⟩ := group_open_pair_to_open (oV.mem_nhds v₁)
    let R := (fun g : G => g • y) '' A
    have mR := (measurable_local_orbit_image y oA).baireMeasurableSet
    obtain ⟨O,oO,he⟩ := mR.residualEq_isOpen
    have hRO : (R ∩ O).Nonempty := by
      by_contra hn
      apply nonmeagre_local_orbit_of_transitive hTrans y oA ⟨1,a₁⟩
      change ∀ᶠ z in residual Y, z ∉ R
      filter_upwards [eventuallyEqSet_iff.1 he] with z hz hR
      exact hn ⟨z,hR,hz.1 hR⟩
    obtain ⟨z,hz,hzO⟩ := hRO
    obtain ⟨a,ha,rfl⟩ := hz
    let τ : Y ≃ₜ Y := Homeomorph.smul a
    let N := τ ⁻¹' O
    have oN : IsOpen N := oO.preimage τ.continuous
    have hy : y ∈ N := hzO
    let S := (fun g : G => g • y) '' V
    have hm : IsMeagre (N \ S) := by
      have h : IsMeagre (O \ R) := by
        change ∀ᶠ z in residual Y, z ∉ O \ R
        filter_upwards [eventuallyEqSet_iff.1 he] with z hz hz'
        exact hz'.2 (hz.2 hz'.1)
      have hs : N \ S ⊆ τ ⁻¹' (O \ R) := by
        rintro w ⟨hw,hn⟩
        refine ⟨hw,?_⟩
        rintro ⟨b,hb,hbw⟩
        apply hn
        refine ⟨a⁻¹*b,hA a ha b hb,?_⟩
        change (a⁻¹*b) • y = w
        rw [mul_smul]
        change b • y = a • w at hbw
        rw [hbw,inv_smul_smul]
      exact (h.preimage_of_isOpenMap τ.continuous τ.isOpenMap).mono hs
    refine Filter.mem_of_superset (oN.mem_nhds hy) ?_
    intro w hw
    let W := V ∩ (fun g : G => g • w) ⁻¹' N
    have oW : IsOpen W := oV.inter (oN.preimage (continuous_id.smul continuous_const))
    have h₁ : (1 : G) ∈ W := ⟨v₁,by change (1 : G) • w ∈ N; simpa only [one_smul] using hw⟩
    have hWs : (((fun g : G => g • w) '' W) ∩ S).Nonempty := by
      by_contra hn
      apply nonmeagre_local_orbit_of_transitive hTrans w oW ⟨1,h₁⟩
      refine hm.mono ?_
      rintro z ⟨g,hg,rfl⟩
      exact ⟨hg.2,fun hz => hn ⟨g • w,⟨g,hg,rfl⟩,hz⟩⟩
    obtain ⟨z,⟨a,ha,rfl⟩,⟨b,hb,hbz⟩⟩ := hWs
    refine ⟨a⁻¹*b,hV a ha.1 b hb,?_⟩
    change (a⁻¹*b) • y = w
    change b • y = a • w at hbz
    rw [mul_smul,hbz,inv_smul_smul]
  intro U oU
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨g,hg,rfl⟩
  let V : Set G := (fun a => g*a) ⁻¹' U
  have oV : IsOpen V := oU.preimage (continuous_const.mul continuous_id)
  have v₁ : (1 : G) ∈ V := by change g*1 ∈ U; simpa only [mul_one] using hg
  have h := (Homeomorph.smul (α := Y) g).isOpenMap.image_mem_nhds (hAt x oV v₁)
  refine Filter.mem_of_superset h ?_
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
  exact ⟨g*a,ha,mul_smul _ _ _⟩

end

end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.isOpenMap_orbit_of_transitive_polish


open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology Pointwise
namespace InvariantsUniversality.SmoothEnvelope

section
variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace X] [MulAction G X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

/-- Only an orbitwise open action chart is needed for Borel stabilizer
hits. In the Becker–Kechris argument use the diagonal section
x ↦ (x,x) of the local-orbit bundle. The condition on open W is
relative to the true orbit, not to its ambient topology. -/
theorem measurable_stabilizer_hits_of_open_orbit_chart
    (f : X → Y) (mf : Measurable f)
    (hStab : ∀ (x : X) (g : G), g • f x = f x ↔ g • x = x)
    (hOpen : ∀ (x : X) (W : Set G), IsOpen W → (1 : G) ∈ W →
      ((fun g : G => g • f x) '' W) ∈
        𝓝[(Set.range (fun g : G => g • f x))] (f x)) :
    ∀ U : Set G, IsOpen U →
      MeasurableSet {x : X | ({g : G | g • x = x} ∩ U).Nonempty} := by
  classical
  obtain ⟨GB,hGc,_,hGB⟩ := exists_countable_basis G
  obtain ⟨YB,hYc,_,hYB⟩ := exists_countable_basis Y
  obtain ⟨s,hs⟩ := exists_dense_seq G
  let ι := {V : Set G // V ∈ GB}
  let yOpen := {A : Set Y // A ∈ YB}
  let : Countable ι := hGc.to_subtype
  let : Countable yOpen := hYc.to_subtype
  have hClosure (x : X) (V : ι) :
      f x ∈ closure ((fun g : G => g • f x) '' V.val) ↔
        ∀ A : yOpen, f x ∈ A.val → ∃ n, s n ∈ V.val ∧ s n • f x ∈ A.val := by
    constructor
    · intro hx A hA
      have oa := hYB.isOpen A.property
      obtain ⟨z,hz,⟨g,hg,rfl⟩⟩ := mem_closure_iff.1 hx A.val oa hA
      let Q := V.val ∩ (fun t : G => t • f x) ⁻¹' A.val
      have oQ : IsOpen Q := (hGB.isOpen V.property).inter
        (oa.preimage (continuous_id.smul continuous_const))
      obtain ⟨_,hq,⟨n,rfl⟩⟩ := hs.inter_open_nonempty Q oQ ⟨g,hg,hz⟩
      exact ⟨n,hq⟩
    · intro hx
      apply mem_closure_iff.2
      intro U oU hU
      obtain ⟨A,hA,hxA,hsub⟩ := hYB.mem_nhds_iff.1 (oU.mem_nhds hU)
      obtain ⟨n,hn,hA'⟩ := hx ⟨A,hA⟩ hxA
      exact ⟨s n • f x,hsub hA',⟨s n,hn,rfl⟩⟩
  have mClos (V : ι) : MeasurableSet {x : X | f x ∈ closure ((fun g : G => g • f x) '' V.val)} := by
    let T (A : yOpen) : Set X := (f ⁻¹' A.val)ᶜ ∪
      ⋃ n : {n : ℕ // s n ∈ V.val}, (fun x => s n.val • f x) ⁻¹' A.val
    have mT (A : yOpen) : MeasurableSet (T A) :=
      ((hYB.isOpen A.property).measurableSet.preimage mf).compl.union
        (MeasurableSet.iUnion fun n => (hYB.isOpen A.property).measurableSet.preimage
          ((continuous_const_smul (s n.val)).measurable.comp mf))
    have he : {x : X | f x ∈ closure ((fun g : G => g • f x) '' V.val)} = ⋂ A, T A := by
      ext x
      change f x ∈ closure ((fun g : G => g • f x) '' V.val) ↔ _
      rw [hClosure,mem_iInter]
      constructor
      · intro h A
        by_cases hA : f x ∈ A.val
        · obtain ⟨n,hn,hAn⟩ := h A hA
          exact Or.inr (mem_iUnion.2 ⟨⟨n,hn⟩,hAn⟩)
        · exact Or.inl hA
      · intro h A hA
        rcases h A with hb | hb
        · exact (hb hA).elim
        · obtain ⟨n,hn⟩ := mem_iUnion.1 hb
          exact ⟨n.val,n.property,hn⟩
    rw [he]
    exact MeasurableSet.iInter mT
  intro U oU
  let P := {p : ι × ι // (1 : G) ∈ p.1.val ∧ ∀ a ∈ p.1.val, ∀ b ∈ p.2.val, a⁻¹*b ∈ U}
  have he : {x : X | ({g : G | g • x = x} ∩ U).Nonempty} =
      ⋃ p : P, {x : X | f x ∈ closure ((fun g : G => g • f x) '' p.val.2.val)} := by
    ext x
    constructor
    · rintro ⟨g,hg,hU⟩
      have hv : (fun p : G × G => p.1⁻¹*p.2) ⁻¹' U ∈ 𝓝 ((1 : G),g) := by
        apply ((continuous_fst.inv.mul continuous_snd).continuousAt).preimage_mem_nhds
        change U ∈ 𝓝 (((1 : G)⁻¹)*g)
        simpa only [inv_one,one_mul] using oU.mem_nhds hU
      obtain ⟨W,hW,V,hV,hb⟩ := mem_nhds_prod_iff.1 hv
      obtain ⟨W',hW',hw,hsw⟩ := hGB.mem_nhds_iff.1 hW
      obtain ⟨V',hV',hvg,hsv⟩ := hGB.mem_nhds_iff.1 hV
      let p : P := ⟨(⟨W',hW'⟩,⟨V',hV'⟩),hw,
        fun a ha b hb' => by
          change (a,b) ∈ (fun p : G × G => p.1⁻¹*p.2) ⁻¹' U
          exact hb ⟨hsw ha,hsv hb'⟩⟩
      exact mem_iUnion.2 ⟨p,subset_closure ⟨g,hvg,(hStab x g).2 hg⟩⟩
    · intro hx
      obtain ⟨p,hp⟩ := mem_iUnion.1 hx
      let R := range (fun g : G => g • f x)
      let S := (fun g : G => g • f x) '' p.val.1.val
      have hN : S ∈ 𝓝[R] (f x) := hOpen x _ (hGB.isOpen p.val.1.property) p.property.1
      obtain ⟨A,oA,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
      obtain ⟨W,hWA,oW,hw⟩ := mem_nhds_iff.1 oA
      obtain ⟨z,hz,⟨b,hb,rfl⟩⟩ := mem_closure_iff.1 hp W oW hw
      obtain ⟨a,ha,hab⟩ := hsub ⟨hWA hz,mem_range_self b⟩
      refine ⟨a⁻¹*b,?_ ,p.property.2 a ha b hb⟩
      apply (hStab x _).1
      change a • f x = b • f x at hab
      rw [mul_smul,← hab,inv_smul_smul]
  rw [he]
  exact MeasurableSet.iUnion fun p => mClos p.val.2

end

end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.measurable_stabilizer_hits_of_open_orbit_chart


open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology
namespace InvariantsUniversality.SmoothEnvelope

section
variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [MulAction G X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

omit [MeasurableSpace X] [MulAction G X] [MeasurableSpace Y] [BorelSpace Y] in
theorem relative_orbit_neighborhood_of_closed
    (y : Y) (hC : IsClosed (range (fun g : G => g • y)))
    (W : Set G) (oW : IsOpen W) (hW : (1 : G) ∈ W) :
    ((fun g : G => g • y) '' W) ∈ 𝓝[range (fun g : G => g • y)] y := by
  let R := range (fun g : G => g • y)
  let : PolishSpace R := hC.polishSpace
  let : MeasurableSpace R := borel R
  let : BorelSpace R := ⟨rfl⟩
  let : MulAction G R :=
    { smul := fun s v => ⟨s • v.val,by
        obtain ⟨t,ht⟩ := v.property
        exact ⟨s*t,(mul_smul s t y).trans (congrArg (fun a : Y => s • a) ht)⟩⟩
      one_smul := fun v => Subtype.ext (one_smul _ _)
      mul_smul := fun s t v => Subtype.ext (mul_smul s t _) }
  let : ContinuousSMul G R := ⟨by
    apply Continuous.subtype_mk
    exact continuous_smul.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hTrans (v w : R) : orbital (G := G) v w := by
    obtain ⟨a,ha⟩ := v.property
    obtain ⟨b,hb⟩ := w.property
    refine ⟨b*a⁻¹,Subtype.ext ?_⟩
    change (b*a⁻¹) • v.val = w.val
    change a • y = v.val at ha
    change b • y = w.val at hb
    rw [← ha,mul_smul,inv_smul_smul,hb]
  let y₀ : R := ⟨y,⟨1,one_smul _ _⟩⟩
  have hs : ((fun g : G => g • y₀) '' W) ∈ 𝓝 y₀ :=
    (isOpenMap_orbit_of_transitive_polish hTrans y₀ W oW).mem_nhds ⟨1,hW,one_smul _ _⟩
  obtain ⟨U,hU,hsub⟩ := (mem_nhds_subtype R y₀ _).1 hs
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨U,hU,?_⟩
  intro z hz
  have h := hsub (show (⟨z,hz.2⟩ : R) ∈ Subtype.val ⁻¹' U from hz.1)
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,hg,congrArg (fun v : R => v.val) he⟩

theorem measurable_stabilizer_hits_of_closed_orbit_realization
    (f : X → Y) (mf : Measurable f)
    (hStab : ∀ (x : X) (g : G), g • f x = f x ↔ g • x = x)
    (hClosed : ∀ x, IsClosed (range (fun g : G => g • f x))) :
    ∀ U : Set G, IsOpen U →
      MeasurableSet {x : X | ({g : G | g • x = x} ∩ U).Nonempty} :=
  measurable_stabilizer_hits_of_open_orbit_chart f mf hStab
    (fun x => relative_orbit_neighborhood_of_closed (f x) (hClosed x))

end

end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.measurable_stabilizer_hits_of_closed_orbit_realization


open Set Function Filter MeasureTheory
open scoped Topology
namespace InvariantsUniversality.SmoothEnvelope

section
variable {G X : Type*} [Group G] [MulAction G X]

def orbitPairSet : Set (X × X) := {p | orbital (G := G) p.1 p.2}

abbrev OrbitBundle (G X : Type*) [Group G] [MulAction G X] :=
  ↥(orbitPairSet (G := G) (X := X))

instance orbitBundleAction : MulAction G (OrbitBundle G X) where
  smul s p := ⟨(p.val.1,s • p.val.2),by
    obtain ⟨t,ht⟩ := p.property
    exact ⟨s*t,(mul_smul s t _).trans (congrArg (fun z : X => s • z) ht)⟩⟩
  one_smul p := Subtype.ext (Prod.ext rfl (one_smul _ _))
  mul_smul s t p := Subtype.ext (Prod.ext rfl (mul_smul s t _))

def bundleAnchor (x : X) : OrbitBundle G X := ⟨(x,x),⟨1,one_smul _ _⟩⟩

theorem bundle_anchor_range (x : X) :
    range (fun g : G => g • bundleAnchor (G := G) x) = {v : OrbitBundle G X | v.val.1 = x} := by
  ext v
  constructor
  · rintro ⟨g,hg⟩
    exact (congrArg (fun z : OrbitBundle G X => z.val.1) hg).symm
  · intro hv
    change v.val.1 = x at hv
    obtain ⟨g,hg⟩ := v.property
    refine ⟨g,Subtype.ext (Prod.ext hv.symm ?_)⟩
    change g • x = v.val.2
    rw [← hv]
    exact hg

end

section
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G X]
  [MeasurableSpace X] [TopologicalSpace X] [T1Space X]
  [TopologicalSpace (OrbitBundle G X)] [PolishSpace (OrbitBundle G X)]
  [BorelSpace (OrbitBundle G X)] [ContinuousSMul G (OrbitBundle G X)]

/-- Exact reduction of the remaining everywhere stabilizer problem
to relative Polish realization of the actual Borel relation
p=(x,y), x F y, with the next-coordinate action. The first
coordinate is fixed by that action and must be continuous. -/
theorem measurable_stabilizer_hits_of_realized_orbit_bundle
    (hProj : Continuous (fun p : OrbitBundle G X => p.val.1)) :
    ∀ U : Set G, IsOpen U →
      MeasurableSet {x : X | ({g : G | g • x = x} ∩ U).Nonempty} := by
  have mA : Measurable (bundleAnchor (G := G) (X := X)) :=
    (measurable_id.prodMk measurable_id).subtype_mk
  apply measurable_stabilizer_hits_of_closed_orbit_realization (bundleAnchor (G := G)) mA
  · intro x g
    constructor
    · intro h
      exact congrArg (fun p : OrbitBundle G X => p.val.2) h
    · intro h
      exact Subtype.ext (Prod.ext rfl h)
  · intro x
    rw [bundle_anchor_range]
    exact isClosed_singleton.preimage hProj

end

end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.measurable_stabilizer_hits_of_realized_orbit_bundle

open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology
namespace InvariantsUniversality.SmoothEnvelope
open InvariantsUniversality.Transport.Transfer InvariantsUniversality.AnchorLookup

universe w
section
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

/-- Borel open hits of the literal stabilizers of an arbitrary Polish Borel
action with Borel orbit equivalence. The independently proved invariant
Polish refinement theorem is from the Chapter 14 dependency, not assumed. -/
theorem measurable_stabilizer_hits_of_borel_orbit
    (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (mF : MeasurableSet {v : X × X | orbital (G := G) v.1 v.2}) :
    ∀ U : Set G, IsOpen U →
      MeasurableSet {x : X | ({g : G | g • x = x} ∩ U).Nonempty} := by
  obtain ⟨M⟩ := borel_action_compact_continuous_realization mAct
  let := upgradeStandardBorel X
  let : TopologicalSpace M.Space := M.topology
  let : PolishSpace M.Space := M.polish
  let : MeasurableSpace M.Space := borel M.Space
  let : BorelSpace M.Space := ⟨rfl⟩
  let : MulAction G M.Space := M.action
  let : ContinuousSMul G M.Space := M.continuousAction
  let P := X × M.Space
  let actionP : MulAction G P :=
    { smul := fun g v => (v.1,g • v.2)
      one_smul := fun v => Prod.ext rfl (one_smul _ _)
      mul_smul := fun g t v => Prod.ext rfl (mul_smul _ _ _) }
  let : MulAction G P := actionP
  let : SMul G P := actionP.toSMul
  let : ContinuousSMul G P := ⟨by
    change Continuous (fun v : G × P => (v.2.1,v.1 • v.2.2))
    have cf : Continuous (fun v : G × P => v.2.1) := continuous_fst.comp continuous_snd
    have cg : Continuous (fun v : G × P => v.1) := continuous_fst
    have cv : Continuous (fun v : G × P => v.2.2) := continuous_snd.comp continuous_snd
    exact cf.prodMk (cg.smul cv)⟩
  let S₀ : Set (X × X) := {v | orbital (G := G) v.1 v.2}
  let e : X × X → P := fun p => (p.1,M.embed p.2)
  have me : Measurable e := measurable_fst.prodMk (M.embedding.measurable.comp measurable_snd)
  have ie : Injective e := fun a b hh =>
    Prod.ext (congrArg (fun p : P => p.1) hh) (M.embedding.injective (congrArg (fun p : P => p.2) hh))
  let S : Set P := e '' S₀
  have mS : MeasurableSet S := (me.measurableEmbedding ie).measurableSet_image.2 mF
  have preserved (g : G) (v : P) (hv : v ∈ S) : g • v ∈ S := by
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := hv
    obtain ⟨t,ht⟩ := hxy
    refine ⟨(x,g • y),⟨g*t,?_⟩,?_⟩
    · change (g*t) • x = g • y
      rw [mul_smul,ht]
    · exact Prod.ext rfl (M.equivariant g y)
  have invS (g : G) (v : P) : g • v ∈ S ↔ v ∈ S :=
    ⟨fun h => by simpa only [inv_smul_smul] using preserved g⁻¹ (g • v) h,preserved g v⟩
  have cProjOld : Continuous (Prod.fst : P → X) := continuous_fst
  obtain ⟨T,oS⟩ :=
    InvariantsUniversality.Transport.RadialModels.invariant_borel_is_open_in_polish_refinement (G := G) mS invS
  let : TopologicalSpace P := T.topology
  let : PolishSpace P := T.polish
  let : BorelSpace P := T.borelSpace
  let : ContinuousSMul G P := T.continuousAction
  let : PolishSpace S := oS.polishSpace
  let actionS : MulAction G S :=
    { smul := fun g v => ⟨g • v.val,preserved g v.val v.property⟩
      one_smul := fun v => Subtype.ext (one_smul _ _)
      mul_smul := fun g t v => Subtype.ext (mul_smul _ _ _) }
  let : MulAction G S := actionS
  let : SMul G S := actionS.toSMul
  let : ContinuousSMul G S := ⟨by
    apply Continuous.subtype_mk
    exact continuous_smul.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let f (x : X) : S := ⟨e (x,x),⟨(x,x),⟨1,one_smul _ _⟩,rfl⟩⟩
  have mf : Measurable f := (me.comp (measurable_id.prodMk measurable_id)).subtype_mk
  have cProj : Continuous (fun v : S => v.val.1) :=
    (continuous_le_dom T.finer cProjOld).comp continuous_subtype_val
  apply measurable_stabilizer_hits_of_closed_orbit_realization f mf
  · intro x g
    constructor
    · intro h
      have hG := congrArg (fun v : S => v.val.2) h
      change g • M.embed x = M.embed x at hG
      exact M.embedding.injective ((M.equivariant g x).trans hG)
    · intro h
      apply Subtype.ext
      exact Prod.ext rfl ((M.equivariant g x).symm.trans (congrArg M.embed h))
  · intro x
    have he : range (fun g : G => g • f x) = {v : S | v.val.1 = x} := by
      ext v
      constructor
      · rintro ⟨g,rfl⟩
        rfl
      · intro hv
        obtain ⟨⟨a,b⟩,hab,he⟩ := v.property
        have hax : a = x := (congrArg Prod.fst he).trans hv
        have h₂ : M.embed b = v.val.2 := congrArg Prod.snd he
        obtain ⟨g,hg⟩ := hab
        refine ⟨g,Subtype.ext (Prod.ext hv.symm ?_)⟩
        change g • M.embed x = v.val.2
        calc
          _ = M.embed (g • x) := (M.equivariant g x).symm
          _ = M.embed b := congrArg M.embed ((congrArg (fun u : X => g • u) hax).symm.trans hg)
          _ = v.val.2 := h₂
    rw [he]
    exact isClosed_singleton.preimage cProj

/-- The full universal smooth-fiber extension, Theorem 9.4.11.
The same Polish group acts on the constructed standard Borel space.
The projection is equivariant and bijective on every individual orbit. -/
theorem universal_smooth_fiber_envelope
    (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (mF : MeasurableSet {v : X × X | orbital (G := G) v.1 v.2}) :
    ∃ m : ProfileMetric G,
      letI : MeasurableSpace (LipschitzProfile m.d) := borel _
      let D := ProfileEnvelope (X := X) m
      StandardBorelSpace D ∧
      MeasurableSet (profileEnvelopeSet (X := X) m) ∧
      Measurable (fun w : G × D => w.1 • w.2) ∧
      Measurable (profileBase m : D → X) ∧
      (∀ (g : G) (d : D), profileBase m (g • d) = g • profileBase m d) ∧
      MeasurableSet {v : D × D | orbital (G := G) v.1 v.2} ∧
      (∀ d : D, ∀ y, orbital (G := G) (profileBase m d) y →
        ∃! e : D, orbital (G := G) d e ∧ profileBase m e = y) ∧
      ∀ {P : Type w} [MeasurableSpace P] [StandardBorelSpace P]
        (E : P → P → Prop), Equivalence E → MeasurableSet {v : P × P | E v.1 v.2} →
        ∀ (h : P → X), Measurable h → (∀ p q, E p q → orbital (G := G) (h p) (h q)) →
        (FiberSmooth {v : X × P | orbital (G := G) v.1 (h v.2)} E ↔
          ∃ u : P → D, Measurable u ∧ (∀ p, profileBase m (u p) = h p) ∧
            ∀ p q, E p q ↔ orbital (G := G) (u p) (u q)) := by
  obtain ⟨m,Q⟩ := universal_smooth_fiber_envelope_of_stabilizer_hits mAct mF
    (measurable_stabilizer_hits_of_borel_orbit mAct mF)
  let : MeasurableSpace (LipschitzProfile m.d) := borel _
  let : BorelSpace (LipschitzProfile m.d) := ⟨rfl⟩
  let D := ProfileEnvelope (X := X) m
  obtain ⟨a,ha⟩ := exists_dense_seq G
  let := polish_lipschitzProfile m.ball ha
  rcases Q with ⟨mD,mA,mπ,mOrb,hUnique,hSuper⟩
  exact ⟨m,mD.standardBorel,mD,mA,mπ,profileBase_equivariant m,mOrb,hUnique,hSuper⟩

end
end InvariantsUniversality.SmoothEnvelope

#print axioms InvariantsUniversality.SmoothEnvelope.measurable_stabilizer_hits_of_borel_orbit
#print axioms InvariantsUniversality.SmoothEnvelope.universal_smooth_fiber_envelope
