import IU11121Presentation
import CountableFamilies16410

/-! Events on which an internal family of conditions is dense.
The family is a ground object, and all unions here are internal. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 2600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
variable {V : ZFCModel.{0}} {x b μ D a c t p r z f e : V.obj}

/-- Graph form of density, including when the event is null. -/
def Rich (V : ZFCModel.{0}) (b μ z D a : V.obj) : Prop :=
  ∀ r, V.mem r b → V.sub r a → ¬ V.atPair μ r z →
    ∃ d, V.mem d D ∧ V.sub d r

theorem dRich (V : ZFCModel.{0}) (b μ z D a : Nat) :
    V.D (fun s => Rich V (s b) (s μ) (s z) (s D) (s a)) := by
  unfold Rich
  int16410

def Down (V : ZFCModel.{0}) (b μ D : V.obj) : Prop :=
  ∀ d, V.mem d D → Positive V.toSets b μ d ∧
    ∀ r, Positive V.toSets b μ r → Stronger V.toSets μ r d → V.mem r D

/-- A ground predicate characterizing the desired Boolean join. -/
def Representative (V : ZFCModel.{0}) (b μ z p D e : V.obj) : Prop :=
  V.mem e b ∧ V.sub e p ∧ Rich V b μ z D e ∧
    ∀ d, V.mem d D → ∃ t, Diff V.toSets d e t ∧ V.atPair μ t z

theorem dRepresentative (V : ZFCModel.{0}) (b μ z p D e : Nat) :
    V.D (fun s => Representative V (s b) (s μ) (s z) (s p) (s D) (s e)) := by
  unfold Representative Rich Diff
  int16410

variable (pr : Probability V.toSets x b μ)
include pr

theorem rich_empty : Rich V b μ V.empty D V.empty := by
  intro r hr sub n
  have u : r = V.empty := V.laws.ext _ _ fun i =>
    ⟨sub i,fun h => (V.laws.empty_spec i h).elim⟩
  exact (n ((null_iff pr hr).mpr (u.symm ▸ pr.2.2.2.1))).elim

theorem rich_zero (h : Rich V b μ V.empty D a) (hr : V.mem r b)
    (s : V.sub r a) (no : ¬ ∃ d, V.mem d D ∧ V.sub d r) :
    V.app μ r = V.empty :=
  (null_iff pr hr).mp (Classical.byContradiction fun hn => no (h _ hr s hn))

theorem rich_binary (ma : V.mem a b) (ha : Rich V b μ V.empty D a)
    (hc : Rich V b μ V.empty D c) (u : UnionOf V.toSets a c t) :
    Rich V b μ V.empty D t := by
  intro r hr sr nz
  by_contra no
  have below (v : V.obj) (sub : V.sub v r) : ¬ ∃ d, V.mem d D ∧ V.sub d v :=
    fun ⟨d,md,s⟩ => no ⟨d,md,fun i h => sub i (s i h)⟩
  obtain ⟨w,hw⟩ := intersection V.laws r a
  have mw := cap_event V.laws pr.1 hr ma hw
  have zw := rich_zero pr ha mw (fun i h => ((hw i).mp h).2)
    (below _ fun i h => ((hw i).mp h).1)
  apply nz
  apply (null_iff pr hr).mpr
  apply split_null V.laws pr hr mw zw
  intro v mv dv
  have s : V.sub v r := fun i h => ((dv i).mp h).1
  apply rich_zero pr hc mv _ (below _ s)
  intro i hi
  exact ((u i).mp (sr _ (s _ hi))).resolve_left fun m =>
    ((dv i).mp hi).2 ((hw i).mpr ⟨s _ hi,m⟩)

theorem rich_limit (mf : V.Map f V.omega b) (inc : Inc V.toSets f)
    (un : UnionSeq V.toSets f e)
    (h : ∀ n, V.mem n V.omega → Rich V b μ V.empty D (V.app f n)) :
    Rich V b μ V.empty D e := by
  intro r hr sr nz
  by_contra no
  obtain ⟨g,mg,read⟩ := restricted_sequence V.laws pr.1 hr mf
  have zeros (n) (hn : V.mem n V.omega) : V.app μ (V.app g n) = V.empty := by
    apply rich_zero pr (h n hn) (mg.2 n hn).1 (fun i hi => ((read n hn i).mp hi).2)
    exact fun ⟨d,md,s⟩ => no ⟨d,md,fun i hi => ((read n hn i).mp (s i hi)).1⟩
  have up : Inc V.toSets g := by
    intro n hn i hi
    obtain ⟨m,l⟩ := (read n hn i).mp hi
    exact (read _ (V.laws.infinity.1.2 n hn) i).mpr ⟨m,inc _ hn _ l⟩
  have join : UnionSeq V.toSets g r := by
    intro i
    constructor
    · intro hi
      obtain ⟨n,hn,m⟩ := (un _).mp (sr _ hi)
      exact ⟨n,hn,(read n hn _).mpr ⟨hi,m⟩⟩
    · rintro ⟨n,hn,m⟩
      exact ((read n hn _).mp m).1
  apply nz
  apply (null_iff pr hr).mpr
  apply V.laws.ext
  intro i
  rw [pr.2.2.2.2.2.2 g r mg up join]
  exact ⟨fun ⟨n,hn,m⟩ => zeros _ hn ▸ m,fun m => (V.laws.empty_spec _ m).elim⟩

variable (hD : Down V b μ D) (rep : Representative V b μ V.empty p D e)
include hD rep

theorem upper (hd : V.mem a D) : Stronger V.toSets μ a e := by
  obtain ⟨w,hw,z⟩ := rep.2.2.2 a hd
  exact ⟨w,hw,(null_iff pr (pr.1.2.2.1 _ _ _ (hD a hd).1.1 rep.1 hw)).mp z⟩

theorem least (mc : V.mem c b)
    (bound : ∀ d, V.mem d D → Stronger V.toSets μ d c) :
    Stronger V.toSets μ e c := by
  obtain ⟨w,hw⟩ := difference V.laws e c
  have mw := pr.1.2.2.1 _ _ _ rep.1 mc hw
  refine ⟨w,hw,rich_zero pr rep.2.2.1 mw (fun i m => ((hw i).mp m).1) ?_⟩
  rintro ⟨d,hd,sd⟩
  obtain ⟨v,dv,zv⟩ := bound d hd
  have eq : d = v := V.laws.ext _ _ fun i => (dv i).trans
    (and_iff_left_of_imp fun h => ((hw i).mp (sd i h)).2) |>.symm
  exact (hD _ hd).1.2 (eq.symm ▸ zv)

theorem null_iff_empty : V.app μ e = V.empty ↔ D = V.empty := by
  constructor
  · intro h
    apply V.laws.ext
    intro d
    refine ⟨fun hd => ?_, fun hd => (V.laws.empty_spec _ hd).elim⟩
    obtain ⟨v,dv,zv⟩ := upper pr hD rep hd
    exfalso
    apply (hD d hd).1.2
    apply split_null V.laws pr (hD d hd).1.1 rep.1 h
    intro w _ dw
    have eq := V.laws.ext w v fun i => (dw i).trans (dv i).symm
    exact eq.symm ▸ zv
  · intro eq
    exact rich_zero pr rep.2.2.1 rep.1 (fun _ m => m)
      (fun ⟨d,hd,_⟩ => V.laws.empty_spec d (eq ▸ hd))

theorem generic_iff {G : Set V.obj} (g : Generic (randomOrder V.laws pr) G) :
    e ∈ G ↔ ∃ d ∈ G, V.mem d D := by
  constructor
  · intro he
    obtain ⟨r,hr,yes|no⟩ := g.ground D
    · exact ⟨r,hr,yes⟩
    obtain ⟨u,i⟩ := intersection V.laws r e
    have vr : Positive V.toSets b μ r := g.valid _ hr
    have vu : Positive V.toSets b μ u :=
      g.valid _ ((filter_cap V.laws pr g vr.1 rep.1 i).mpr ⟨hr,he⟩)
    obtain ⟨d,hd,sd⟩ := rep.2.2.1 u vu.1 (fun z m => ((i z).mp m).2)
      (mt (null_iff pr vu.1).mp vu.2)
    exact (no d ⟨(hD d hd).1,vr,agrees_sub V.laws pr
      (fun z m => ((i z).mp (sd z m)).1)⟩ hd).elim
  · rintro ⟨d,hd,md⟩
    exact lift_event V.laws pr g hd rep.1 (upper pr hD rep md)

end IU11122
