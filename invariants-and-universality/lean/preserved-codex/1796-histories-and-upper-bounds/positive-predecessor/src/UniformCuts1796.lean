import FiniteTests1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {Z Q d x y : M.obj}

def AtCut (M : ZFCModel.{0}) (x y z u : M.obj) :=
  ∃ A m e i r a b, Components M z A m e i r ∧ M.atPair x z a ∧ M.atPair y z b ∧
    Test M r a b u

theorem at_cut {H : GroupCode M} {r : M.obj} (R : Restricted G k Z)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (hz : M.mem (diagram H r) Z) (q : Radius M) :
    AtCut M x y (diagram H r) (frac q) ↔ q.small r (M.app x (diagram H r)) (M.app y (diagram H r)) := by
  have ax := (((R.sections _).mp hx).1.2 _ hz).2
  have ay := (((R.sections _).mp hy).1.2 _ hz).2
  constructor
  · rintro ⟨_,_,_,_,_,a,b,c,xa,yb,u⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp c)
    rw [map_at ((R.sections _).mp hx).1 xa,map_at ((R.sections _).mp hy).1 yb]
    exact test_iff.mp u
  · exact fun u => ⟨H.carrier,H.mul,H.id,H.inv,r,_,_,components_iff.mpr rfl,ax,ay,test_iff.mpr u⟩

theorem supported (R : Restricted G k Z) (hx : M.mem x G.carrier) :
    ∃ S, FiniteSet M S ∧ M.sub S Z ∧ ∀ (H : GroupCode M) r, M.mem (diagram H r) Z →
      ¬M.mem (diagram H r) S → M.app x (diagram H r) = H.id := by
  obtain ⟨A,fin,h⟩ := ((R.sections _).mp hx).2.2
  obtain ⟨S,c⟩ := meet M A Z
  exact ⟨S,finite_sub (fun _ v => ((c _).mp v).1) fin,fun _ v => ((c _).mp v).2,
    fun H r hz no => h H r hz (fun a => no ((c _).mpr ⟨a,hz⟩))⟩

theorem sup_round (h : Fractions M Q) (L : Family M k Q Z) (R : Restricted G k Z)
    (D : SupGraph G Z d) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (q : Radius M) (small : q.small d x y) :
    ∃ u : Radius M, u.le q ∧ ¬q.le u ∧ u.small d x y := by
  obtain ⟨A,fa,sa,ax⟩ := supported G R hx
  obtain ⟨B,fb,sb,by'⟩ := supported G R hy
  let S := M.sUnion (M.pair A B)
  have sz : M.sub S Z := by
    intro z hz
    obtain ⟨U,hU,zu⟩ := (M.laws.union_spec _ _).mp hz
    rcases (M.laws.pair_spec _ _ _).mp hU with rfl|rfl
    · exact sa _ zu
    · exact sb _ zu
  obtain ⟨U,start,c⟩ := small_fraction_set h q
  obtain ⟨r,u⟩ := M.relate S U (push x (M.env y))
    (fun s => AtCut M (s 2) (s 3) (s 0) (s 1)) (by unfold AtCut Components Test; sets16410)
  change M.Rel S U r (AtCut M x y) at u
  have val {a} (ha : M.mem a G.carrier) := ((R.sections _).mp ha).2.1
  obtain ⟨w,hw,b⟩ := finite_tests (finite_union fa fb) u start (fun z v hz hv => by
    obtain ⟨p,rfl,_,_⟩ := (c _).mp hv
    have zZ := sz _ hz
    obtain ⟨H,e,_,rfl,g⟩ := L _ zZ
    obtain ⟨s,le,lt,cut⟩ := g.gauge.rounded _ _ (val hx _ _ zZ) (val hy _ _ zZ) q
      ((D _ _ hx hy q).mp small _ _ zZ)
    rcases radius_le_total s p with sp|ps
    · exact ⟨_,hv,(at_cut G R hx hy zZ p).mpr
        (g.gauge.upper _ _ (val hx _ _ zZ) (val hy _ _ zZ) s p sp cut),fun _ _ h => h⟩
    · refine ⟨_,(c _).mpr ⟨s,rfl,le,lt⟩,(at_cut G R hx hy zZ s).mpr cut,?_⟩
      intro j hj old
      have jZ := sz _ hj
      obtain ⟨J,f,_,rfl,u⟩ := L _ jZ
      exact (at_cut G R hx hy jZ s).mpr (u.gauge.upper _ _ (val hx _ _ jZ) (val hy _ _ jZ)
        p s ps ((at_cut G R hx hy jZ p).mp old)))
  obtain ⟨p,rfl,le,lt⟩ := (c _).mp hw
  refine ⟨p,le,lt,(D _ _ hx hy p).mpr ?_⟩
  intro H e z
  by_cases hit : M.mem (diagram H e) S
  · exact (at_cut G R hx hy z p).mp (b _ hit)
  · have na := fun a => hit ((M.laws.union_spec _ _).mpr ⟨A,(M.laws.pair_spec _ _ _).mpr (.inl rfl),a⟩)
    have nb := fun a => hit ((M.laws.union_spec _ _).mpr ⟨B,(M.laws.pair_spec _ _ _).mpr (.inr rfl),a⟩)
    rw [ax _ _ z na,by' _ _ z nb]
    obtain ⟨_,g⟩ := factor H L z
    exact g.gauge.diag _ H.unit_mem p

end IU1796.Ground
