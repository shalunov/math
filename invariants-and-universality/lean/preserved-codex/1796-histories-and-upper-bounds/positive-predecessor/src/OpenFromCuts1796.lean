import ProductDistance1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {d : M.obj}

theorem right_uniform (g : GaugeCore G d) {a} (ha : M.mem a G.carrier) (q : Radius M) :
    ∃ p : Radius M, ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
      p.small d x y → q.small d (G.prod x a) (G.prod y a) := by
  have diff {x y} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (r : Radius M) :
      r.small d x y ↔ r.small d G.id (difference G x y) := by
    have h := g.left _ _ _ (inverse_mem G hx) hx hy r
    have u : G.prod (G.inverse x) x = G.id := (G.inv_law _ hx).1
    rw [u] at h
    exact h
  obtain ⟨p,control⟩ := g.control a ha q
  refine ⟨p,fun x y hx hy hit => (diff (product_mem G hx ha) (product_mem G hy ha) _).mpr ?_⟩
  rw [difference_right G ha hx hy]
  unfold conjugate
  rw [inverse_inverse G ha]
  exact control _ (product_mem G (inverse_mem G hx) hy) ((diff hx hy p).mp hit)

theorem two_steps (q : Radius M) : ∃ p s : Radius M, p.sum p s ∧ s.le q := by
  obtain ⟨_,D⟩ := dyadic_denominators (M := M)
  obtain ⟨i,hi,_,le,_⟩ := dyadic_radius_coinitial D M.laws.infinity.1.1 q
  let p := dyadicRadius D _ (M.laws.infinity.1.2 _ hi)
  obtain ⟨s,h⟩ := radius_sum_exists p p
  exact ⟨p,s,h,le_radius (dyadic_sum_le_prev D hi s h) le⟩

def BallTopology (d t : M.obj) := ∀ V, M.mem V t ↔ M.sub V G.carrier ∧
  ∀ x, M.mem x V → ∃ q : Radius M, ∀ y, M.mem y G.carrier → q.small d x y → M.mem y V

theorem ball_topology {Q : M.obj} (h : Fractions M Q) (d : M.obj) : ∃ t, BallTopology G d t := by
  obtain ⟨s,c⟩ := M.cut (M.power G.carrier) (push Q (push G.carrier (M.env d)))
    (fun v => ∀ x, M.mem x (v 0) → ∃ u, M.mem u (v 1) ∧
      ∀ y, M.mem y (v 2) → Test M (v 3) x y u → M.mem y (v 0)) (by unfold Test; sets16410)
  refine ⟨s,fun V => ⟨?_,?_⟩⟩
  · intro hv
    obtain ⟨sub,f⟩ := (c _).mp hv
    refine ⟨(M.laws.power_spec _ _).mp sub,fun x hx => ?_⟩
    obtain ⟨u,hu,r⟩ := f _ hx
    obtain ⟨q,rfl⟩ := (h _).mp hu
    exact ⟨q,fun y hy hit => r _ hy (test_iff.mpr hit)⟩
  · rintro ⟨sub,f⟩
    refine (c _).mpr ⟨(M.laws.power_spec _ _).mpr sub,fun x hx => ?_⟩
    obtain ⟨q,r⟩ := f _ hx
    exact ⟨_,h.has q,fun y hy hit => r _ hy (test_iff.mp hit)⟩

theorem center_open (g : GaugeCore G d) (c : BallTopology G d t)
    {x} (hx : M.mem x G.carrier) (q : Radius M) :
    ∃ U, M.mem U t ∧ M.mem x U ∧ ∀ y, M.mem y U ↔ M.mem y G.carrier ∧ q.small d x y := by
  obtain ⟨U,u⟩ := M.cut G.carrier (push d (push x (M.env (frac q))))
    (fun s => Test M (s 1) (s 2) (s 0) (s 3)) (by unfold Test; sets16410)
  have b (y) : M.mem y U ↔ M.mem y G.carrier ∧ q.small d x y :=
    (u _).trans (and_congr_right' test_iff)
  refine ⟨U,(c _).mpr ⟨fun _ h => ((b _).mp h).1,?_⟩,(b _).mpr ⟨hx,g.diag _ hx q⟩,b⟩
  intro y yu
  obtain ⟨hy,hit⟩ := (b _).mp yu
  obtain ⟨r,le,lt,e⟩ := g.rounded _ _ hx hy q hit
  obtain ⟨s,w,sum,small⟩ := radius_positive_slack q r le lt
  exact ⟨s,fun z hz p => (b _).mpr ⟨hz,g.upper _ _ hx hz w q small
    (g.triangle _ _ _ hx hy hz r s w sum e p)⟩⟩

theorem group_from_cuts (g : GaugeCore G d) (c : BallTopology G d t) :
    GroupTopology G t := by
  have sub (U) (hu : M.mem U t) := ((c _).mp hu).1
  have loc (U) (hu : M.mem U t) := ((c _).mp hu).2
  refine ⟨sub,(c _).mpr ⟨fun _ h => (M.laws.empty_spec _ h).elim,
    fun _ h => (M.laws.empty_spec _ h).elim⟩,(c _).mpr ⟨fun _ h => h,
    fun _ _ => ⟨twoRadius M,fun _ h _ => h⟩⟩,?_,?_,?_,?_⟩
  · intro F h
    refine (c _).mpr ⟨?_,?_⟩
    · intro x hx
      obtain ⟨U,hu,xu⟩ := (M.laws.union_spec _ _).mp hx
      exact sub _ (h _ hu) _ xu
    · intro x hx
      obtain ⟨U,hu,xu⟩ := (M.laws.union_spec _ _).mp hx
      obtain ⟨q,b⟩ := loc _ (h _ hu) _ xu
      exact ⟨q,fun y hy p => (M.laws.union_spec _ _).mpr ⟨U,hu,b y hy p⟩⟩
  · intro U V W hu hv inter
    refine (c _).mpr ⟨fun x xw => sub _ hu _ ((inter _).mp xw).1,?_⟩
    intro x xw
    obtain ⟨xu,xv⟩ := (inter _).mp xw
    have hx := sub _ hu _ xu
    obtain ⟨q,a⟩ := loc _ hu _ xu
    obtain ⟨r,b⟩ := loc _ hv _ xv
    rcases radius_le_total q r with le|le
    · exact ⟨q,fun y hy p => (inter _).mpr ⟨a y hy p,b y hy (g.upper _ _ hx hy q r le p)⟩⟩
    · exact ⟨r,fun y hy p => (inter _).mpr ⟨a y hy (g.upper _ _ hx hy r q le p),b y hy p⟩⟩
  · intro x y hx hy U hu hit
    obtain ⟨q,b⟩ := loc _ hu _ hit
    obtain ⟨p,v,sum,le⟩ := two_steps q
    obtain ⟨r,ctrl⟩ := right_uniform G g hy p
    obtain ⟨V,hv,xv,e⟩ := center_open G g c hx r
    obtain ⟨W,hw,yw,f⟩ := center_open G g c hy p
    refine ⟨V,W,hv,hw,xv,yw,?_⟩
    intro a z av zw
    obtain ⟨ha,xa⟩ := (e _).mp av
    obtain ⟨hz,yz⟩ := (f _).mp zw
    have t1 := product_mem G hx hy
    have t2 := product_mem G ha hz
    exact b _ t2 (g.upper _ _ t1 t2 v q le (g.triangle _ _ _ t1 (product_mem G ha hy) t2
      p p v sum (ctrl _ _ hx ha xa) ((g.left _ _ _ ha hy hz p).mp yz)))
  · intro x hx U hu hit
    obtain ⟨q,b⟩ := loc _ hu _ hit
    have ix := inverse_mem G hx
    obtain ⟨r,ctrl⟩ := right_uniform G g ix q
    obtain ⟨V,hv,xv,e⟩ := center_open G g c hx r
    refine ⟨V,hv,xv,?_⟩
    intro y yv
    obtain ⟨hy,xy⟩ := (e _).mp yv
    have iy := inverse_mem G hy
    apply b _ iy
    apply (g.left _ _ _ hy ix iy q).mpr
    have eq : G.prod y (G.inverse y) = G.prod x (G.inverse x) :=
      (G.inv_law _ hy).2.trans (G.inv_law _ hx).2.symm
    rw [eq]
    exact ctrl _ _ hy hx (g.symm _ _ hx hy r xy)

theorem gauge_of_core {Q : M.obj} (h : Fractions M Q) (g : GaugeCore G d) :
    ∃ t, LeftGauge G t d := by
  obtain ⟨t,c⟩ := ball_topology G h d
  refine ⟨t,group_from_cuts G g c,g.bounded,g.upper,g.rounded,g.diag,g.separates,
    g.symm,g.triangle,g.left,?_,fun _ _ _ hu xu => ((c _).mp hu).2 _ xu⟩
  intro x hx q
  obtain ⟨V,hv,_,v⟩ := center_open G g c hx q
  exact ⟨V,hv,v⟩

end IU1796.Ground
