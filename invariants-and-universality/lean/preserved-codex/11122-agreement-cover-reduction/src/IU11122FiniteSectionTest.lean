import IU11122PositiveSectionFactor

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

/-- A finite witness of strictly super-threshold section mass. The
witness W indexes active rectangles only. The actual parameter event e
is its union intersected with the given positive condition. -/
def WindowCharge (V : ZFCModel.{0}) (b μ a f W r : V.obj) :=
  ∃ e v, V.mem e b ∧ V.atPair μ e v ∧ V.mem r v ∧
    ∀ t, V.mem t e ↔ (∃ i, V.mem i W ∧ ∃ d, V.atPair f i d ∧ V.mem t d) ∧ V.mem t a

def WindowActive (V : ZFCModel.{0}) (q H n z W : V.obj) :=
  ∀ i, V.mem i V.omega → V.mem i W → ActiveTag V q H n z i

def WindowHit (V : ZFCModel.{0}) (b μ a f q H L n z r : V.obj) :=
  ∃ W, V.mem W L ∧ WindowCharge V b μ a f W r ∧ WindowActive V q H n z W

theorem dWindowActive (V : ZFCModel.{0}) (q H n z W : Nat) :
    V.D (fun s => WindowActive V (s q) (s H) (s n) (s z) (s W)) := by
  unfold WindowActive
  repeat' first | apply dActiveTag | apply D.every | apply D.imp | apply liftatom |
    apply tIndex | apply tOmega

theorem dWindowCharge (V : ZFCModel.{0}) (b μ a f W r : Nat) :
    V.D (fun s => WindowCharge V (s b) (s μ) (s a) (s f) (s W) (s r)) := by
  unfold WindowCharge
  int16410

theorem dWindowHit (V : ZFCModel.{0}) (b μ a f q H L n z r : Nat) :
    V.D (fun s => WindowHit V (s b) (s μ) (s a) (s f) (s q) (s H) (s L) (s n) (s z) (s r)) := by
  unfold WindowHit
  repeat' first | apply dWindowCharge | apply dWindowActive | apply D.some | apply D.both |
    apply D.atom

theorem section_window_iff (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (mf : V.Map f V.omega b) (ma : V.mem a b)
    (fin : ∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega)
    (me : V.mem e b) (rule : ∀ t, V.mem t e ↔ SectionTest V q H f n z t)
    (md : V.mem d b) (hd : Intersection V.toSets e a d) :
    V.mem r (V.app μ d) ↔ WindowHit V b μ a f q H L n z r := by
  obtain ⟨_,mμ⟩ := pr.2.1
  constructor
  · intro hit
    obtain ⟨w,mw,mask⟩ := active_roster alg mf q H n z
    obtain ⟨l,pref,read⟩ := measurable_prefixes pr.1 mw
    have un := (active_union mf mw mask).mpr rule
    obtain ⟨h,mh,cap⟩ := event_intersections pr.1 ma
    obtain ⟨g,mg,inc,uni,eq⟩ := intersection_chain mh cap pref.1 pref.increasing
      (pref.union mw un) me
    have ed : d = V.app h e := V.laws.ext _ _ fun t => (hd t).trans (cap _ me t).symm
    rw [ed] at hit
    obtain ⟨m,mm,large⟩ := (pr.2.2.2.2.2.2 _ _ mg inc uni r).mp hit
    obtain ⟨W,wh⟩ := V.cut m (push q (push H (push n (V.env z))))
      (fun s => ActiveTag V (s 1) (s 2) (s 3) (s 4) (s 0)) (dActiveTag V 1 2 3 4 0)
    have wiff (i) : V.mem i W ↔ V.mem i m ∧ ActiveTag V q H n z i := wh i
    have sb : V.sub W m := fun i mi => ((wiff i).mp mi).1
    have sm : V.sub m V.omega := V.omega_ord.1 _ mm
    have sw := smaller_domain (V := V) (u := m) (j := V.omega)
      ⟨sm,finite_num V mm⟩ sb (fun i mi => sm i (sb i mi))
    refine ⟨W,(fin _).mpr sw,⟨_,_,(mg.2 m mm).1,(mμ.2 _ (mg.2 m mm).1).2,large,?_⟩,
      fun i _ mi => ((wiff i).mp mi).2⟩
    intro t
    rw [eq m mm,cap _ (pref.1.2 m mm).1,read m mm t]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ⟨i,mi,hit⟩
      by_cases yes : ActiveTag V q H n z i
      · rw [(mask _ (sm i mi)).1 yes] at hit
        exact ⟨i,(wiff i).mpr ⟨mi,yes⟩,_,(mf.2 _ (sm i mi)).2,hit⟩
      rw [(mask _ (sm i mi)).2 yes] at hit
      exact (V.laws.empty_spec _ hit).elim
    rintro ⟨i,mi,v,edge,hit⟩
    obtain ⟨im,yes⟩ := (wiff _).mp mi
    exact ⟨i,im,by rw [(mask _ (sm i im)).1 yes,map_at mf edge]; exact hit⟩
  rintro ⟨W,mW,⟨u,v,mu,edge,hit,hu⟩,act⟩
  rw [← map_at mμ edge] at hit
  refine measure_mono pr mu md ?_ _ hit
  intro t mt
  obtain ⟨⟨i,mi,l,en,ml⟩,ta⟩ := (hu t).mp mt
  have iw := ((fin W).mp mW).1 i mi
  exact (hd t).mpr ⟨(rule t).mpr ⟨i,iw,act i iw mi,l,en,ml⟩,ta⟩

theorem full_section_iff (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (mf : V.Map f V.omega b) (ma : V.mem a b)
    (fin : ∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega)
    (me : V.mem e b) (rule : ∀ t, V.mem t e ↔ SectionTest V q H f n z t) :
    Stronger V.toSets μ a e ↔
      ∀ r, V.mem r (V.app μ a) → WindowHit V b μ a f q H L n z r := by
  obtain ⟨d,hd⟩ := intersection V.laws e a
  have md := cap_event V.laws pr.1 me ma hd
  have equiv (r) := section_window_iff (r := r) alg pr mf ma fin me rule md hd
  constructor
  · rintro ⟨v,dv,zero⟩ r mr
    have mv := pr.1.2.2.1 _ _ _ ma me dv
    exact (equiv r).mp (measure_le_off_patch pr ma md mv zero
      (fun t _ no hit => (hd t).mpr ⟨Classical.byContradiction fun out =>
        no ((dv t).mpr ⟨hit,out⟩),hit⟩) _ mr)
  intro h
  obtain ⟨v,dv⟩ := difference V.laws a e
  have mv := pr.1.2.2.1 _ _ _ ma me dv
  have cut := pr.2.2.1
  refine ⟨v,dv,cancel_mass (cut _ md) (cut _ mv) (cut _ ma)
    (pr.2.2.2.2.2.1 _ _ _ md mv ?_ ?_) fun r mr => (equiv r).mpr (h r mr)⟩
  · exact fun t td tv => ((dv t).mp tv).2 ((hd t).mp td).1
  intro t
  rw [hd t,dv t]
  tauto

end
end IU11122
