module
public import IU1183MetricDensity
@[expose] public section
open Set Function Filter Topology
open scoped Cardinal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183

universe u v
variable {D : Type u} {Y : Type v} [MetricSpace D] [MetricSpace Y]
set_option maxHeartbeats 700000

/-- A dense union of countably many uniformly separated sets. No cardinal
regularity is required of the density of the space. -/
theorem separated_dense (Y : Type v) [MetricSpace Y] :
    ∃ T : ℕ → Set Y, Dense (⋃ n, T n) ∧
      ∀ n, (T n).Pairwise (fun a b => 1 / ((n : ℝ) + 1) ≤ dist a b) := by
  classical
  have net (n : ℕ) :
      ∃ S : Set Y, S.Pairwise (fun a b => 1 / ((n : ℝ) + 1) ≤ dist a b) ∧
        ∀ x : Y, ∃ y ∈ S, dist x y < 1 / ((n : ℝ) + 1) := by
    let r := 1 / ((n : ℝ) + 1)
    let K := {s : Set Y | s.Pairwise (fun a b => r ≤ dist a b)}
    obtain ⟨S,hS⟩ := zorn_subset K (by
      intro C sub hc
      refine ⟨⋃₀ C,?_,fun s hs => subset_sUnion_of_mem hs⟩
      intro a ha b hb hne
      obtain ⟨s,hs,ha⟩ := mem_sUnion.mp ha
      obtain ⟨t,ht,hb⟩ := mem_sUnion.mp hb
      rcases hc.total hs ht with h | h
      · exact (sub ht) (h ha) hb hne
      · exact (sub hs) ha (h hb) hne)
    refine ⟨S,hS.1,fun x => ?_⟩
    by_contra! h
    have hin : insert x S ∈ K := by
      refine pairwise_insert.mpr ⟨hS.1,fun y hy _ => ⟨h y hy,?_⟩⟩
      rw [dist_comm]
      exact h y hy
    have hx : x ∈ S := (hS.2 hin (subset_insert _ _)) (mem_insert _ _)
    exact (h x hx).not_gt (by rw [dist_self]; positivity)
  choose T ht hn using net
  refine ⟨T,?_,ht⟩
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,h⟩ := exists_nat_one_div_lt hε
  obtain ⟨y,hy,he⟩ := hn n x
  exact ⟨y,mem_iUnion.mpr ⟨n,hy⟩,he.trans h⟩

/-- Order the dense centers. A point well inside the ball of its first
center and sufficiently far from every earlier center has a locally
constant center on the corresponding layer. The two margins leave room
to pass to the closure. -/
private theorem center_layers {C : Set D} (hC : Dense C) (color : C → ℕ)
    (R : ℝ) (hR : 0 < R) :
    ∃ S : ℕ → Set D, (∀ n, IsClosed (S n)) ∧ (⋃ n, interior (S n)) = univ ∧
      ∃ c : ∀ n, S n → C, (∀ n x, color (c n x) = (Nat.unpair n).1) ∧
        (∀ n x, dist x.val (c n x).val < R) ∧
        ∀ n, ∃ δ > 0, ∀ x y : S n, dist x y < δ → c n x = c n y := by
  let d (n : ℕ) := 1 / (((Nat.unpair n).2 : ℝ) + 1)
  have pd (n) : 0 < d n := by unfold d; positivity
  let U (n : ℕ) := {x : D | ∃ a : C, color a = (Nat.unpair n).1 ∧
    dist x a.val ≤ R - 4 * d n ∧ ∀ b : C, WellOrderingRel b a → R - d n ≤ dist x b.val}
  let S (n : ℕ) := closure (U n)
  refine ⟨S,fun _ => isClosed_closure,?_,?_⟩
  · apply eq_univ_of_forall
    intro x
    let B := {a : C | dist x a.val < R}
    have hn : B.Nonempty := by
      obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hC x) R hR
      exact ⟨⟨y,hy⟩,hxy⟩
    obtain ⟨a,ha,hmin⟩ := WellOrderingRel.isWellOrder.wf.has_min B hn
    change dist x a.val < R at ha
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < (R - dist x a.val) / 5 by linarith)
    let n := Nat.pair (color a) k
    have hd : d n < (R - dist x a.val) / 5 := by
      simpa only [d,n,Nat.unpair_pair] using hk
    refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    refine mem_of_superset (Metric.ball_mem_nhds x (pd n)) ?_
    intro y hy
    have hyx := Metric.mem_ball.mp hy
    apply subset_closure
    refine ⟨a,by simp only [n,Nat.unpair_pair],?_,fun b hb => ?_⟩
    · linarith only [dist_triangle y x a.val,hyx,hd]
    · have he : R ≤ dist x b.val := le_of_not_gt fun h => hmin b h hb
      rw [dist_comm] at hyx
      linarith only [dist_triangle x y b.val,he,hyx]
  · have witness (n : ℕ) (x : S n) :
        ∃ a : C, color a = (Nat.unpair n).1 ∧ dist x.val a.val ≤ R - 3 * d n ∧
          ∀ b : C, WellOrderingRel b a → R - 2 * d n ≤ dist x.val b.val := by
      obtain ⟨y,⟨a,ha,hya,hb⟩,hxy⟩ :=
        Metric.mem_closure_iff.mp (show x.val ∈ closure (U n) from x.2) _ (pd n)
      refine ⟨a,ha,?_,fun b he => ?_⟩
      · linarith only [dist_triangle x.val y a.val,hxy,hya]
      · rw [dist_comm] at hxy
        linarith only [dist_triangle y x.val b.val,hxy,hb b he]
    choose c hc hnear hfar using witness
    refine ⟨c,hc,fun n x => ?_,fun n => ⟨d n,pd n,?_⟩⟩
    · linarith only [hnear n x,pd n]
    · intro x y hxy
      rw [Subtype.dist_eq] at hxy
      rcases trichotomous_of WellOrderingRel (c n x) (c n y) with h|h|h
      · rw [dist_comm] at hxy
        linarith only [hxy,hnear n x,hfar n y _ h,dist_triangle y.val x.val (c n x).val]
      · exact h
      · linarith only [hxy,hnear n y,hfar n x _ h,dist_triangle x.val y.val (c n y).val]

/-- Each scale admits a countable closed cover by sets carrying continuous
maps to Y whose close image pairs have small distance in D. The interiors
cover D, including when neither metric space is separable. -/
theorem separated_cover
    (hd : Cardinal.lift.{v} (metricDensity D) ≤ Cardinal.lift.{u} (metricDensity Y))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ S : ℕ → Set D, (∀ n, IsClosed (S n)) ∧ (⋃ n, interior (S n)) = univ ∧
      ∃ h : ∀ n, S n → Y, (∀ n, Continuous (h n)) ∧
        ∀ n, ∃ δ > 0, ∀ a b : S n, dist (h n a) (h n b) < δ → dist a.val b.val < ε := by
  obtain ⟨C,hC,he⟩ := (metricDensity_isLeast D).1
  obtain ⟨T,hT,hs⟩ := separated_dense Y
  have ht := (metricDensity_isLeast Y).2 ⟨_,hT,rfl⟩
  rw [← he] at hd
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp (hd.trans (Cardinal.lift_le.mpr ht))
  choose color hc using fun a : C => mem_iUnion.mp (f a).2
  obtain ⟨S,hcl,hcov,c,hcolor,hnear,hloc⟩ := center_layers hC color (ε / 2) (half_pos hε)
  let h (n : ℕ) (x : S n) := (f (c n x)).val
  refine ⟨S,hcl,hcov,h,fun n => ?_,fun n => ?_⟩
  · obtain ⟨δ,hδ,hfix⟩ := hloc n
    refine Metric.continuous_iff.mpr fun x r hr => ⟨δ,hδ,fun y hy => ?_⟩
    unfold h
    rw [hfix y x hy,dist_self]
    exact hr
  · let m := (Nat.unpair n).1
    have hm (x : S n) : h n x ∈ T m := by
      have ht' := hc (c n x)
      rw [hcolor] at ht'
      exact ht'
    refine ⟨1 / ((m : ℝ) + 1),by positivity,fun a b hab => ?_⟩
    have heq : h n a = h n b :=
      by_contra fun hne => (hs m (hm a) (hm b) hne).not_gt hab
    have hce : c n a = c n b := f.injective (Subtype.ext heq)
    have ha := hnear n a
    rw [hce] at ha
    have hb := hnear n b
    rw [dist_comm] at hb
    linarith only [dist_triangle a.val (c n b).val b.val,ha,hb]

#print axioms separated_dense
#print axioms separated_cover
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
