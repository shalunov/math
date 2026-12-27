import IU8101MissedBlocks

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P : M.obj → Prop}
variable {I J U H K x' y' : M.obj}

variable {E R T L : M.obj}

theorem bp_test (p : B.Valid) (ad : AD M)
    (d : D (base M) P) (o : B.chart.Borel (fun x => P x.val)) : B.BP P := by
  have v := test_of_borel (C:=B.chart) d o
  have w : B.chart.Borel (B.chart.test (cut B.chart P)) := fun S σ => ⟨_,v.2 S σ,fun _ => Iff.rfl⟩
  exact (borel_bp p ad w).congr (fun x hx => cut_iff B.chart d ⟨x,hx⟩)

namespace Divides
variable (s : B.Divides I J)
include s

theorem section_bp (ad : AD M) (d : Definable (M:=M) P)
    (t : B.chart.Borel (fun z => P z.val)) (hx : M.mem x (B.block I).Y) :
    (B.block J).BP (fun y => P (B.merge I x y)) := by
  let f : Chart.Continuous (B.block J).chart B.chart :=
    ⟨fun y => ⟨_,s.pair hx y.property⟩,B.merge I x,fun v => B.mergeV I (V.const _) v,
      fun _ => rfl,fun _ k => ⟨k,fun _ v => s.near (s.first.diag hx k) v⟩⟩
  exact bp_test s.second ad (d (B.mergeV _ (V.const _) (V.root M))) (f.preimage t)

theorem sub_tail (r : B.Divides H L) (a : M.sub H I) :
    ∃ D, (B.block L).Divides D J := by
  obtain ⟨D,e⟩ := sep L ((V.root M).mem (V.const I))
  refine ⟨D,r.second,fun _ h => ((e _).mp h).1,fun i => ?_⟩
  change M.mem i J ↔ M.mem i L ∧ ¬ M.mem i D
  rw [s.right,e,r.right]
  exact ⟨fun h => ⟨⟨h.1,fun u => h.2 (a _ u)⟩,fun u => h.2 u.2⟩,
    fun h => ⟨h.1.1,fun u => h.2 ⟨h.1,u⟩⟩⟩

theorem fixed_head (ad : AD M) (r : B.Divides H L) (a : M.sub H I)
    (d : Definable (M:=M) P) (t : B.chart.Borel (fun z => P z.val))
    (v : ∀ x, M.mem x (B.block I).Y → (B.block J).Small (fun y => P (B.merge I x y)))
    (hx : M.mem x (B.block H).Y) :
    (B.block L).Small (fun y => P (B.merge H x y)) := by
  obtain ⟨D,g⟩ := s.sub_tail r a
  apply (g.ku_bp (P:=fun y => P (B.merge H x y)) ad (fun y => d (B.mergeV H (V.const _) y)) (r.section_bp ad d t hx)).mpr
  apply small_empty
  intro w hw bad
  apply bad
  let y₀ := (B.block J).center 0
  let z := B.merge H x ((B.block L).merge D w y₀)
  have hz : M.mem z B.Y := r.pair hx (g.pair hw (s.second.point 0))
  apply (v (rest M I z) (rest_mem s.sub hz)).mono
  intro y hy h
  let z' := B.merge H x ((B.block L).merge D w y)
  have hz' : M.mem z' B.Y := r.pair hx (g.pair hw hy)
  have f : rest M J z' = y := by
    rw [← rest_rest (show M.sub J L from g.other) z']
    unfold z'
    rw [(r.recover hx (g.pair hw hy)).2,(g.recover hw hy).2]
  have e : rest M I z' = rest M I z := by
    apply On.ext (rest_spec _ _ _).1 (rest_spec _ _ _).1
    intro i hi
    rw [(rest_spec _ _ _).2 _ hi,(rest_spec _ _ _).2 _ hi]
    unfold z z'
    rw [r.merge_spec _ _ _ (s.sub _ hi),r.merge_spec _ _ _ (s.sub _ hi)]
    by_cases m : M.mem i H
    · rw [ite_eq_left m,ite_eq_left m]
    have l : M.mem i L := (r.right i).mpr ⟨s.sub i hi,m⟩
    have u : M.mem i D := by
      apply not_not.mp
      intro k
      exact ((s.right i).mp ((g.right _).mpr ⟨l,k⟩)).2 hi
    rw [ite_eq_right m,ite_eq_right m,g.merge_spec _ _ i l,g.merge_spec _ _ i l,
      ite_eq_left u,ite_eq_left u]
  have j := s.assemble hz'
  rw [e,f] at j
  rwa [j]

theorem failure_event (ad : AD M) (h : CBER M B.X B.Dm B.C R E)
    (k : M.sub B.I (initial M n.v)) (u : (B.block J).Ergodic E)
    (t : B.chart.Borel (B.chart.test T)) :
    ∃ W, M.sub W (Q M B.X E B.I) ∧
      (∀ z, M.mem z (Q M B.X E B.I) → (M.mem z W ↔ ¬ Require B E I J T z)) ∧
      B.chart.Borel (fun z => M.mem (q M B.X E B.I z.val) W) ∧
      B.Small (fun z => M.mem (q M B.X E B.I z) W) ∧
      ∀ H L, B.Divides H L → M.sub H I → ∀ x, M.mem x (B.block H).Y →
        (B.block L).Small (fun y => M.mem (q M B.X E B.I (B.merge H x y)) W) := by
  obtain ⟨A₀,_,b,e,_⟩ := s.kuratowski_ulam ad t
  have l : M.sub I (initial M n.v) := fun i v => k _ (s.sub i v)
  obtain ⟨W,j,f,g,_⟩ := failure_cylinder ad h s.sub k
    ((bounded_chart h.codes l _).mpr b) ((bounded_chart h.codes k _).mpr t)
  have r (z) (hz : M.mem z (Q M B.X E B.I)) : M.mem z W ↔ ¬ Require B E I J T z := by
    rw [f _ hz]
    apply not_congr
    exact ⟨fun m x hx eq a => m _ hx eq ((e _ hx).mpr a),
      fun m x hx eq a => m _ hx eq ((e _ hx).mp a)⟩
  let P := fun z => M.mem (q M B.X E B.I z) W
  have d : Definable (M:=M) P := fun z =>
    (qV (V.const _) (V.const _) (V.const _) z).mem (V.const _)
  have o : B.chart.Borel (fun z => P z.val) := (bounded_chart h.codes k _).mp g
  have v (x) (hx : M.mem x (B.block I).Y) : (B.block J).Small (fun y => P (B.merge I x y)) :=
    (s.missed_section ad h k u t hx).mono (fun _ hy m => (r _ (q_mem (s.pair hx hy))).mp m)
  refine ⟨W,j,r,o,?_,fun _ _ a l => fun _ hx => s.fixed_head ad a l d o v hx⟩
  exact (s.ku_bp ad d (bp_test s.valid ad (d (V.root M)) o)).mpr
    (small_empty _ (fun x hx b => b (v x hx)))
end Divides
end ProductSpace
end IU8101.FO
