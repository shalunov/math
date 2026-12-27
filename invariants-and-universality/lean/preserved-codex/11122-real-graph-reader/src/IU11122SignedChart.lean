import IU11122ImageBorel

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

def SignedChart (V : ZFCModel.{0}) (d S E : V.obj) :=
  V.Map E (V.power V.omega) S ∧
  ∃ I F g h, CantorChart V d I F ∧ SignedMaps V S I g h ∧
    ∀ b, V.mem b (V.power V.omega) → V.app E b = V.app h (V.app F b)

theorem make_signed_chart (hd : Dyadic V d) (hs : ∀ z, V.mem z S ↔ SignedCut V z) :
    ∃ E, SignedChart V d S E := by
  obtain ⟨I,_,hi,_⟩ := make_interval V
  obtain ⟨F,ch⟩ := make_chart hd hi
  obtain ⟨T,g,h,iso⟩ := signed_maps hi
  have eq := V.laws.ext S T (fun z => (hs z).trans (iso.signed z).symm)
  subst T
  obtain ⟨E,m,e⟩ := compose_internal ch.2.2.1 iso.inverse
  exact ⟨E,m,I,F,g,h,ch,iso,e⟩

theorem signed_chart_spec (ch : SignedChart V d S E) (sb : V.sub b V.omega) :
    ∃ f y, PathRun V b f ∧ Limit4 V V.omega d f y ∧ Normalized V y ∧ Psi V y (V.app E b) := by
  obtain ⟨_,I,F,g,h,ca,iso,e⟩ := ch
  obtain ⟨f,hf,lim⟩ := ca.2.2.2 b sb
  have m := (V.laws.power_spec _ _).mpr sb
  rw [e b m]
  exact ⟨f,_,hf,lim,chart_normal ca sb,iso.unscale _ (ca.2.2.1.2 b m).1⟩

theorem signed_chart_eq (ch : SignedChart V d S E) (sb : V.sub b V.omega)
    (hf : PathRun V b f) (lim : Limit4 V V.omega d f y) (ps : Psi V y x) :
    V.app E b = x := by
  obtain ⟨_,I,F,g,h,ca,iso,e⟩ := ch
  have m := (V.laws.power_spec _ _).mpr sb
  rw [e b m]
  apply psi_unique (iso.unscale _ (ca.2.2.1.2 _ m).1)
  rw [chart_unique ca sb hf lim]
  exact ps

theorem image_equiv (ca : CantorChart V d I F) (iso : SignedMaps V S I g h)
    (e : ∀ b, V.mem b (V.power V.omega) → V.app E b = V.app h (V.app F b))
    (mb : V.mem b (V.power V.omega)) (mx : V.mem x S) :
    V.app E b = x ↔ V.app F b = V.app g x := by
  rw [e b mb]
  constructor
  · intro eq
    exact (iso.right (chart_normal ca ((V.laws.power_spec _ _).mp mb))).symm.trans
      (congrArg (V.app g) eq)
  intro eq
  rw [eq,iso.left ((iso.signed _).mp mx)]

theorem signed_chart_inj (ch : SignedChart V d S E) : V.InjOn E (V.power V.omega) := by
  obtain ⟨me,I,F,g,h,ca,iso,e⟩ := ch
  intro a b ma mb eq
  have mx := (me.2 _ mb).1
  exact chart_inj ca a b ma mb (((image_equiv ca iso e ma mx).mp eq).trans
    ((image_equiv ca iso e mb mx).mp rfl).symm)

theorem signed_chart_meas (ch : SignedChart V d S E) (rb : Rays V (V.power V.omega) b)
    (rc : Rays V S c) : Meas V.toSets (V.power V.omega) b S c E := by
  obtain ⟨me,I,F,g,h,ca,iso,e⟩ := ch
  refine meas_signed rb.1 rc iso.signed me ?_
  intro s sq
  obtain ⟨q,br⟩ := sq.rise
  refine obs_congr (chart_ray ca rb q) ?_
  intro z mz
  rw [e _ mz]
  exact (psi_test (chart_normal ca ((V.laws.power_spec _ _).mp mz))
    (iso.unscale _ (ca.2.2.1.2 _ mz).1) br.bridge).symm

theorem phi_meas (iso : SignedMaps V S I g h) (rb : Rays V S b) (rc : Rays V I c) :
    Meas V.toSets S b I c g := by
  refine ray_meas rb.1 rc iso.forward ?_
  intro q
  by_cases inr' : Interior V q
  · obtain ⟨s,br⟩ := inverse_ratio inr'
    exact obs_congr (obs_ray rb s) fun x mx =>
      (phi_test ((iso.signed _).mp mx) (iso.normalize x mx) br).symm
  exact obs_congr (obs_const rb.1 False) fun x mx => iff_of_false id fun m =>
    inr' (normal_mem (normalized_interval iso.interval (iso.forward.2 _ mx).1) m)

/-- Closed range in the order chart. Every two-sided rational neighbourhood
meeting the image characterizes membership, also for closed restrictions. -/
theorem signed_chart_closed (ch : SignedChart V d S E) (cu : PrefixClosed V U) :
    ∃ I F g h, CantorChart V d I F ∧ SignedMaps V S I g h ∧
      ∀ x, V.mem x S → ((∃ a, V.mem a U ∧ V.app E a = x) ↔
        ClosePrefix V U F (V.app g x) V.empty V.empty) := by
  obtain ⟨_,I,F,g,h,ca,iso,e⟩ := ch
  refine ⟨_,_,_,_,ca,iso,?_⟩
  intro x mx
  rw [chart_closed ca cu (normalized_interval iso.interval (iso.forward.2 _ mx).1)]
  exact exists_congr fun a => and_congr_right fun ma => image_equiv ca iso e (cu.1 _ ma) mx

theorem obs_chart_image (ch : SignedChart V d S E) (rc : Rays V S c)
    (cu : PrefixClosed V U) :
    Observed V S c (fun z => ∃ a, V.mem a U ∧ V.app E a = z) := by
  obtain ⟨I,F,g,h,ca,iso,iff'⟩ := signed_chart_closed ch cu
  obtain ⟨r,hr⟩ := signed_borel V I
  exact obs_congr (pull_observed (phi_meas iso rc hr) (obs_closure ca.2.1 hr U F))
    fun z m => (iff' z m).symm

end
end IU11122
