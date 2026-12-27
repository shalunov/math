import IU11122ClosedChart

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

/-- On subsets of omega the very same membership generators are
individual coordinate cylinders. On signed cuts they are rational rays. -/
def Rays (V : ZFCModel.{0}) (X b : V.obj) :=
  Generated V.toSets X b (SignedRay V X)

theorem obs_ray (rb : Rays V X b) (i : V.obj) : Observed V X b (fun z => V.mem i z) := by
  obtain ⟨a,ha⟩ := V.cut X (V.env i) (fun t => V.mem (t 1) (t 0)) (D.atom V 1 0)
  exact ⟨a,rb.2.1 a ⟨i,ha⟩,fun z m => (ha z).trans (and_iff_right m)⟩

theorem ray_meas (sig : Sigma V.toSets X b) (rc : Rays V Y c) (mf : V.Map f X Y)
    (obs : ∀ i, Observed V X b (fun z => V.mem i (V.app f z))) :
    Meas V.toSets X b Y c f := by
  refine measurable_generated rc sig mf ?_
  rintro a ⟨i,ha⟩
  obtain ⟨s,m,eq⟩ := obs i
  refine ⟨s,m,fun z => ?_⟩
  have sub := (V.laws.power_spec _ _).mp (sig.1 s m)
  exact ⟨fun h => ⟨sub z h,(ha _).mpr ⟨(mf.2 _ (sub z h)).1,(eq _ (sub z h)).mp h⟩⟩,
    fun ⟨m,k⟩ => (eq _ m).mpr ((ha _).mp k).2⟩

theorem pull_observed {P : V.obj → Prop} (mf : Meas V.toSets X b Y c f)
    (h : Observed V Y c P) : Observed V X b (fun z => P (V.app f z)) := by
  obtain ⟨a,m,eq⟩ := h
  obtain ⟨s,ms,ps⟩ := mf.2 a m
  exact ⟨s,ms,fun z mz => (ps z).trans ((and_iff_right mz).trans (eq _ (mf.1.2 _ mz).1))⟩

theorem obs_prefix (rb : Rays V X b) (u : V.obj) (mn : V.mem n V.omega) :
    Observed V X b (fun z => SameBits V u z n) := by
  · let rel : GroundRelation V := fun t i z => V.mem i (t 0) → (V.mem i (t 1) ↔ V.mem i z)
    have dr : InternallyCodedRelation V rel := by intro idx i z; unfold rel; int16410
    refine obs_congr (obs_all rb.1 (enumerate_nat V) dr (push n (V.env u)) ?_) ?_
    swap
    · intro z _
      exact ⟨fun h i m => h i (V.omega_ord.1 n mn _ m) m,fun h i _ => h i⟩
    intro i _
    apply obs_imp rb.1 (V.mem i n)
    by_cases h : V.mem i u
    · exact obs_congr (obs_ray rb i) (fun _ _ => ⟨fun m => iff_of_true h m,fun e => e.mp h⟩)
    exact obs_congr (obs_not rb.1 (obs_ray rb i)) (fun _ _ => ⟨fun m => iff_of_false h m,fun e => mt e.mpr h⟩)


def SafePrefix (V : ZFCModel.{0}) (X a n u : V.obj) :=
  ∀ z, V.mem z X → SameBits V u z n → V.mem z a

theorem obs_open (rb : Rays V (V.power V.omega) b)
    (op : ∀ z, V.mem z (V.power V.omega) → V.mem z a →
      ∃ n, V.mem n V.omega ∧ SafePrefix V (V.power V.omega) a n z) :
    Observed V (V.power V.omega) b (fun z => V.mem z a) := by
  obtain ⟨K,small,hK⟩ := finite_alphabet (V.refl_bound V.omega)
  have en : Enumerated V K := onto_of_small small ⟨_,(hK _).mpr (finite_zero V _)⟩
  let rel : GroundRelation V := fun t n z =>
    ∃ u, V.mem u (t 0) ∧ SafePrefix V (t 1) (t 2) n u ∧ SameBits V u z n
  have dr : InternallyCodedRelation V rel := by
    intro idx n z
    unfold rel SafePrefix SameBits
    int16410
  refine obs_congr (obs_some rb.1 (enumerate_nat V) dr (push K (push (V.power V.omega) (V.env a))) ?_) ?_
  swap
  · intro z mz
    constructor
    · rintro ⟨_,_,_,_,safe,eq⟩
      exact safe z mz eq
    intro ma
    obtain ⟨n,mn,h⟩ := op z mz ma
    obtain ⟨u,hu⟩ := V.cut n (V.env z) (fun s => V.mem (s 0) (s 1)) (D.atom V 0 1)
    have sub : V.sub u n := fun _ m => ((hu _).mp m).1
    have eq : SameBits V u z n := fun i m => (hu _).trans (and_iff_right m)
    have mu := (hK _).mpr ⟨fun _ m => V.omega_ord.1 _ mn _ (sub _ m),fin_sub (finite_num V mn) sub⟩
    exact ⟨n,mn,u,mu,fun v mv e => h v mv (fun i mi => (eq i mi).symm.trans (e i mi)),eq⟩
  intro n mn
  let test : GroundRelation V := fun t u z => SafePrefix V (t 0) (t 1) (t 2) u ∧ SameBits V u z (t 2)
  have dt : InternallyCodedRelation V test := by
    intro idx u z
    unfold test SafePrefix SameBits
    int16410
  exact obs_some rb.1 en dt (push (V.power V.omega) (push a (V.env n)))
    (fun u _ => obs_and rb.1 (obs_const rb.1 _) (obs_prefix rb u mn))

theorem chart_ray (ch : CantorChart V d I F) (rb : Rays V (V.power V.omega) b) (p : V.obj) :
    Observed V (V.power V.omega) b (fun z => V.mem p (V.app F z)) := by
  obtain ⟨a,ha⟩ := V.cut (V.power V.omega) (push F (V.env p)) (fun t =>
    ∃ y, V.atPair (t 1) (t 0) y ∧ V.mem (t 2) y) (by int16410)
  have eq (z) (mz : V.mem z (V.power V.omega)) : V.mem z a ↔ V.mem p (V.app F z) := by
    rw [ha,and_iff_right mz]
    exact ⟨fun ⟨_,e,m⟩ => (map_at ch.2.2.1 e).symm ▸ m,fun m => ⟨_,(ch.2.2.1.2 _ mz).2,m⟩⟩
  refine obs_congr (obs_open rb (a := a) ?_) eq
  intro z mz ma
  obtain ⟨n,mn,h⟩ := chart_open_ray ch ((V.laws.power_spec _ _).mp mz) ((eq z mz).mp ma)
  exact ⟨n,mn,fun v mv same => (eq _ mv).mpr (h _ ((V.laws.power_spec _ _).mp mv) same)⟩

end
end IU11122
