import IU11122JointOpenSections

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

/-- Every measurable rectangle-generated event has internal graphs of
its sections on both sides. Use one generated subalgebra for both. -/
def BothSections (V : ZFCModel.{0}) (S c y b e : V.obj) :=
  (∀ z, V.mem z S → ∃ l, V.mem l b ∧ ∀ u, V.mem u l ↔ V.mem u y ∧ V.atPair e z u) ∧
  (∀ u, V.mem u y → ∃ l, V.mem l c ∧ ∀ z, V.mem z l ↔ V.mem z S ∧ V.atPair e z u)

theorem rectangle_probes (sy : Sigma V.toSets y b) (ss : Sigma V.toSets S c)
    (prod : IU11121.Product V.toSets S c y b Y δ) (mz : V.mem z S) (mu : V.mem u y) :
    (∃ h, Meas V.toSets y b Y δ h ∧ ∀ v, V.mem v y → V.app h v = V.ordered z v) ∧
    (∃ k, Meas V.toSets S c Y δ k ∧ ∀ v, V.mem v S → V.app k v = V.ordered v u) := by
  constructor
  · obtain ⟨r,rel⟩ := V.relate y Y (V.env z)
      (fun s => s 1 = V.ordered (s 2) (s 0)) (by int16410)
    obtain ⟨h,mh,read⟩ := select rel (fun v mv => ⟨_,(prod.1 _).mpr ⟨_,_,mz,mv,rfl⟩,rfl⟩)
    have eval (v) (mv : V.mem v y) : V.app h v = V.ordered z v := read _ mv
    refine ⟨h,measurable_generated prod.2 sy mh ?_,eval⟩
    rintro e ⟨l,t,_,mt,p⟩
    obtain ⟨a,ma,rule⟩ := realize_observed sy (obs_and sy (obs_const sy (V.mem z l))
      (show Observed V y b (fun v => V.mem v t) from ⟨_,mt,fun _ _ => Iff.rfl⟩))
    refine ⟨a,ma,fun v => (rule v).trans (and_congr_right fun mv => ?_)⟩
    rw [eval v mv]
    exact (product_entry p z v).symm
  obtain ⟨r,rel⟩ := V.relate S Y (V.env u)
    (fun s => s 1 = V.ordered (s 0) (s 2)) (by int16410)
  obtain ⟨h,mh,read⟩ := select rel (fun v mv => ⟨_,(prod.1 _).mpr ⟨_,_,mv,mu,rfl⟩,rfl⟩)
  have eval (v) (mv : V.mem v S) : V.app h v = V.ordered v u := read _ mv
  refine ⟨h,measurable_generated prod.2 ss mh ?_,eval⟩
  rintro e ⟨l,t,ml,_,p⟩
  obtain ⟨a,ma,rule⟩ := realize_observed ss (obs_and ss
    (show Observed V S c (fun v => V.mem v l) from ⟨_,ml,fun _ _ => Iff.rfl⟩)
    (obs_const ss (V.mem u t)))
  refine ⟨a,ma,fun v => (rule v).trans (and_congr_right fun mv => ?_)⟩
  rw [eval v mv]
  exact (product_entry p v u).symm

theorem both_sections (sy : Sigma V.toSets y b) (ss : Sigma V.toSets S c)
    (prod : IU11121.Product V.toSets S c y b Y δ) (me : V.mem e δ)
    (mz : V.mem z S) (mu : V.mem u y) : BothSections V S c y b e := by
  constructor
  · intro w mw
    obtain ⟨h,mh,read⟩ := (rectangle_probes sy ss prod mw mu).1
    obtain ⟨t,mt,pre⟩ := mh.2 _ me
    exact ⟨_,mt,fun v => (pre v).trans (and_congr_right fun mv => by rw [read v mv]; rfl)⟩
  intro w mw
  obtain ⟨h,mh,read⟩ := (rectangle_probes sy ss prod mz mw).2
  obtain ⟨t,mt,pre⟩ := mh.2 _ me
  exact ⟨_,mt,fun v => (pre v).trans (and_congr_right fun mv => by rw [read v mv]; rfl)⟩

theorem section_maps (both : BothSections V S c y b e) :
    ∃ L R, V.Map L S b ∧ V.Map R y c ∧
      (∀ z, V.mem z S → ∀ u, V.mem u (V.app L z) ↔ V.mem u y ∧ V.atPair e z u) ∧
      (∀ u, V.mem u y → ∀ z, V.mem z (V.app R u) ↔ V.mem z S ∧ V.atPair e z u) := by
  obtain ⟨l,ll⟩ := V.relate S b (push y (V.env e)) (fun s =>
    ∀ u, V.mem u (s 1) ↔ V.mem u (s 2) ∧ V.atPair (s 3) (s 0) u) (by int16410)
  obtain ⟨r,rr⟩ := V.relate y c (push S (V.env e)) (fun s =>
    ∀ z, V.mem z (s 1) ↔ V.mem z (s 2) ∧ V.atPair (s 3) z (s 0)) (by int16410)
  obtain ⟨L,ml,vl⟩ := select ll both.1
  obtain ⟨R,mr,vr⟩ := select rr both.2
  exact ⟨L,R,ml,mr,vl,vr⟩

end
end IU11122
