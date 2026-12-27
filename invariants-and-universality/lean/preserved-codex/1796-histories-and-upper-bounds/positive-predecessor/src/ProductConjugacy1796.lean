import UniformCuts1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {Z Q d a : M.obj}

def AtControl (M : ZFCModel.{0}) (a u z v : M.obj) :=
  ∃ A m e i r b, Components M z A m e i r ∧ M.atPair a z b ∧ Control M A e m i r b u v

theorem at_control {H : GroupCode M} {r : M.obj} (R : Restricted G k Z)
    (ha : M.mem a G.carrier) (hz : M.mem (diagram H r) Z) (q p : Radius M) :
    AtControl M a (frac q) (diagram H r) (frac p) ↔
      ∀ x, M.mem x H.carrier → p.small r H.id x →
        q.small r H.id (turn H (M.app a (diagram H r)) x) := by
  have ma := (R.sections _).mp ha
  rw [← control_iff H (ma.2.1 H r hz) q p]
  constructor
  · rintro ⟨_,_,_,_,_,b,c,ab,u⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp c)
    rw [map_at ma.1 ab]
    exact u
  · exact fun u => ⟨H.carrier,H.mul,H.id,H.inv,r,_,components_iff.mpr rfl,(ma.1.2 _ hz).2,u⟩

theorem control_down {H : GroupCode M} {r : M.obj} (R : Restricted G k Z)
    (ha : M.mem a G.carrier) (hz : M.mem (diagram H r) Z) (g : LeftGauge H t r)
    {q p v : Radius M} (le : v.le p)
    (h : AtControl M a (frac q) (diagram H r) (frac p)) :
    AtControl M a (frac q) (diagram H r) (frac v) :=
  (at_control G R ha hz q v).mpr (fun _ hx hit =>
    (at_control G R ha hz q p).mp h _ hx (g.upper _ _ H.unit_mem hx v p le hit))

theorem sup_conjugacy (h : Fractions M Q) (L : Family M k Q Z) (R : Restricted G k Z)
    (D : SupGraph G Z d) (ha : M.mem a G.carrier) (q : Radius M) :
    ∃ p : Radius M, ∀ x, M.mem x G.carrier → p.small d G.id x → q.small d G.id (turn G a x) := by
  obtain ⟨S,fin,sz,defaultAt⟩ := supported G R ha
  obtain ⟨U,start,c⟩ := small_fraction_set h q
  obtain ⟨r,u⟩ := M.relate S U (push a (M.env (frac q)))
    (fun s => AtControl M (s 2) (s 3) (s 0) (s 1))
    (by unfold AtControl Components Control Test Mult; sets16410)
  change M.Rel S U r (AtControl M a (frac q)) at u
  obtain ⟨w,hw,b⟩ := finite_tests fin u start (fun z v hz hv => by
    obtain ⟨p,rfl,le,lt⟩ := (c _).mp hv
    have zZ := sz _ hz
    obtain ⟨H,e,_,rfl,g⟩ := L _ zZ
    obtain ⟨s,localBound⟩ := conjugacy H g.gauge (((R.sections _).mp ha).2.1 _ _ zZ) q
    have hit := (at_control G R ha zZ q s).mpr localBound
    rcases radius_le_total p s with ps|sp
    · exact ⟨_,hv,control_down G R ha zZ g.gauge ps hit,fun _ _ h => h⟩
    · have hs := (c _).mpr ⟨s,rfl,le_radius sp le,fun qs => lt (le_radius qs sp)⟩
      refine ⟨_,hs,hit,?_⟩
      intro j hj old
      have jZ := sz _ hj
      obtain ⟨J,f,_,rfl,o⟩ := L _ jZ
      exact control_down G R ha jZ o.gauge sp old)
  obtain ⟨p,rfl,le,_⟩ := (c _).mp hw
  refine ⟨p,fun x hx hit => (D _ _ G.unit_mem (turn_mem G ha hx) q).mpr ?_⟩
  intro H e z
  have small := (D _ _ G.unit_mem hx p).mp hit _ _ z
  rw [R.neutral _ _ z] at small
  have xh := ((R.sections _).mp hx).2.1 H e z
  unfold turn
  rw [R.neutral _ _ z,R.product _ _ (product_mem G (inverse_mem G ha) hx) ha _ _ z,
    R.product _ _ (inverse_mem G ha) hx _ _ z,R.inverse _ ha _ _ z]
  by_cases yes : M.mem (diagram H e) S
  · exact (at_control G R ha z q p).mp (b _ yes) _ xh small
  · rw [defaultAt _ _ z yes,inverse_identity H]
    have unit : H.prod H.id (M.app x (diagram H e)) = M.app x (diagram H e) := (H.unit_law _ xh).1
    have unit' : H.prod (M.app x (diagram H e)) H.id = M.app x (diagram H e) := (H.unit_law _ xh).2
    rw [unit,unit']
    obtain ⟨_,g⟩ := factor H L z
    exact g.gauge.upper _ _ H.unit_mem xh p q le small

end IU1796.Ground
