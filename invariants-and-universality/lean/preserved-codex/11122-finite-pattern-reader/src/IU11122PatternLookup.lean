import IU11122FiniteCode
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {m T H U W Z X Y : V.obj}

/-- Compare arbitrary answer relations to the accepted finite assignments.
This also works when the input itself is new in the extension. -/
def Accept (V : ZFCModel.{0}) (ans : V.obj → V.obj → Prop) (u e : V.obj) :=
  ∃ z, V.mem z e ∧ ∀ i, V.mem i u → ans i (V.app z i)

theorem accept_table (ans : V.obj → V.obj → Prop) (us : V.sub u s)
    (maps : ∀ z, V.mem z e → V.Map z s V.two) (table : Table V u e l) :
    Accept V ans u e ↔ Accept V ans u l := by
  constructor
  · rintro ⟨z,hz,m⟩
    obtain ⟨a,ma,eq⟩ := restrict_map (V := V) (maps _ hz) us
    have sub := (graph_sub (V := V) ma (maps _ hz) us).mpr fun i hi => (eq i hi).symm
    exact ⟨a,(table _).mpr ⟨ma,z,hz,sub⟩,fun i hi => (eq i hi).symm ▸ m i hi⟩
  · rintro ⟨a,ha,m⟩
    obtain ⟨ma,z,hz,sub⟩ := (table _).mp ha
    have eq := (graph_sub (V := V) ma (maps _ hz) us).mp sub
    exact ⟨z,hz,fun i hi => (eq i hi).symm ▸ m i hi⟩

theorem hit_iff_accept (F : V.obj) (mt : V.Map T m c) (te : V.atPair T i e)
    (us : V.sub u s) (maps : ∀ z, V.mem z e → V.Map z s V.two) :
    Hit V F u T i ↔ Accept V (V.atPair F) u e := by
  constructor
  · rintro ⟨a,z,ta,za,ok⟩
    have eq := (map_at mt ta).symm.trans (map_at mt te)
    subst a
    refine ⟨z,za,?_⟩
    intro k hk
    obtain ⟨v,fv,zv⟩ := ok _ hk
    rw [map_at (maps _ za) zv]
    exact fv
  · rintro ⟨z,ze,h⟩
    exact ⟨e,z,te,ze,fun k hk => ⟨_,h k hk,((maps _ ze).2 _ (us _ hk)).2⟩⟩

theorem round_transfer {F : V.obj} (eq : ∀ i, V.mem i m → (Hit V F u T i ↔ Hit V F u Z i))
    (ra : Round V F u T m a) : Round V F u Z m a :=
  ⟨ra.1,ra.2.1.imp_right (eq _ ra.1).mp,fun i hi h => ra.2.2 i hi ((eq _ hi).mpr h)⟩

theorem ground_replace (F : V.obj) (ay : Algebra V s y c) (us : V.sub u s)
    (mt : V.Map T m c) (row : PackedRow V u T m Z X) (ra : Round V F u T m a) :
    Round V F u Z m a := by
  refine round_transfer ?_ ra
  intro i hi
  obtain ⟨e,L,te,zl,tb⟩ := row.2 _ hi
  have maps (z) (hz : V.mem z e) := (ay.1 z).mp
    ((V.laws.power_spec _ _).mp (ay.2.1.1 _ (pair_domain mt te).2) _ hz)
  exact (hit_iff_accept F mt te us maps).trans ((accept_table _ us maps tb).trans
    (hit_iff_accept F row.1 zl (fun _ h => h : V.sub u u) (fun _ h => ((tb _).mp h).1)).symm)

theorem ground_packed_eval (ay : Algebra V s y c) (tab : Tables V s y c ν q h d f U H)
    (pack : Packed V d U H Z) {F : V.obj} (ev : Eval V F d U H W) :
    Eval V F d U Z W := by
  obtain ⟨_,rows⟩ := pack.rows
  refine ⟨ev.1,?_⟩
  intro n hn
  obtain ⟨a,ra,wa,qa⟩ := ev.2 _ hn
  exact ⟨a,ground_replace F ay (tab.finite _ hn).1 (tab.row _ hn).1 (rows _ hn) ra,wa,qa⟩

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem extension_hit (F : (𝓔).obj) (mt : V.Map T m c) (te : V.atPair T i e)
    (us : V.sub u s) (maps : ∀ z, V.mem z e → V.Map z s V.two) :
    Hit 𝓔 F (ι u) (ι T) (ι i) ↔ Accept V (fun k v => (𝓔).atPair F (ι k) (ι v)) u e := by
  constructor
  · rintro ⟨b,w,hb,hz,read⟩
    have cm := check_map P gen mt
    have eq := (map_at cm hb).symm.trans (map_at cm ((old_edge P gen T i e).mpr te))
    subst b
    obtain ⟨z,ze,rfl⟩ := (old_members P gen e _).mp hz
    refine ⟨z,ze,?_⟩
    intro k hk
    obtain ⟨v,fv,zv⟩ := read (ι k) ((old_iff P gen _ _).mpr hk)
    have vw := map_at (check_map P gen (maps _ ze)) zv
    rw [check_app P gen (maps _ ze) (us _ hk)] at vw
    rw [vw]
    exact fv
  · rintro ⟨z,ze,h⟩
    refine ⟨ι e,ι z,(old_edge P gen T i e).mpr te,(old_iff P gen _ _).mpr ze,?_⟩
    intro k hk
    obtain ⟨i,hi,rfl⟩ := (old_members P gen u _).mp hk
    exact ⟨_,h _ hi,(old_edge P gen z _ _).mpr ((maps _ ze).2 _ (us _ hi)).2⟩

theorem extension_replace (F : (𝓔).obj) (ay : Algebra V s y c) (us : V.sub u s)
    (mt : V.Map T m c) (row : PackedRow V u T m Z X)
    {v : (𝓔).obj} (ra : Round 𝓔 F (ι u) (ι T) (ι m) v) :
    Round 𝓔 F (ι u) (ι Z) (ι m) v := by
  refine round_transfer ?_ ra
  intro w hw
  obtain ⟨i,hi,rfl⟩ := (old_members P gen m _).mp hw
  obtain ⟨e,L,te,zl,tb⟩ := row.2 _ hi
  have maps (z) (hz : V.mem z e) := (ay.1 z).mp
    ((V.laws.power_spec _ _).mp (ay.2.1.1 _ (pair_domain mt te).2) _ hz)
  exact (extension_hit P gen F mt te us maps).trans ((accept_table _ us maps tb).trans
    (extension_hit P gen F row.1 zl (fun _ h => h : V.sub u u)
      (fun _ h => ((tb _).mp h).1)).symm)

theorem extension_packed_eval (ay : Algebra V s y c) (tab : Tables V s y c ν q h d f U H)
    (pack : Packed V d U H Z) {F L : (𝓔).obj} (ev : Eval 𝓔 F (ι d) (ι U) (ι H) L) :
    Eval 𝓔 F (ι d) (ι U) (ι Z) L := by
  obtain ⟨_,mH⟩ := tab.graphs
  obtain ⟨_,mZ⟩ := pack.graphs
  obtain ⟨_,rows⟩ := pack.rows
  refine ⟨ev.1,?_⟩
  intro w hw
  obtain ⟨n,hn,rfl⟩ := (old_members P gen V.omega _).mp hw
  obtain ⟨a,ra,wa,qa⟩ := ev.2 _ hw
  refine ⟨a,?_,wa,qa⟩
  rw [check_app P gen tab.supports hn,check_app P gen mH hn,check_app P gen tab.dy.map hn] at ra
  rw [check_app P gen tab.supports hn,check_app P gen mZ hn,check_app P gen tab.dy.map hn]
  exact extension_replace P gen F ay (tab.finite _ hn).1 (tab.row _ hn).1 (rows _ hn) ra

end
end IU11122
