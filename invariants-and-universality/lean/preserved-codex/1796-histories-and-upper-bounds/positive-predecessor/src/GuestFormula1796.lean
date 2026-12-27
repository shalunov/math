import GaugeSemantics1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

def Clean (M : ZFCModel.{0}) (A Q d : M.obj) : Prop :=
  ∀ z, M.mem z d → ∃ x y u, M.mem x A ∧ M.mem y A ∧ M.mem u Q ∧
    z = M.ordered (M.ordered x y) u

theorem dClean (M : ZFCModel.{0}) (A Q d : Nat) :
    M.D (fun s => Clean M (s A) (s Q) (s d)) := by
  have aux : M.D (fun s => ∀ z, M.mem z (s d) → ∃ x y u v, M.mem x (s A) ∧
      M.mem y (s A) ∧ M.mem u (s Q) ∧ v = M.ordered x y ∧ z = M.ordered v u) := by sets16410
  apply aux.congr
  intro s
  constructor
  · intro h z hz
    obtain ⟨x,y,u,_,hx,hy,hu,rfl,e⟩ := h z hz
    exact ⟨x,y,u,hx,hy,hu,e⟩
  · intro h z hz
    obtain ⟨x,y,u,hx,hy,hu,e⟩ := h z hz
    exact ⟨x,y,u,_,hx,hy,hu,rfl,e⟩

theorem trim {Q d : M.obj} (h : Fractions M Q) (g : LeftGauge G t d) :
    ∃ r, Clean M G.carrier Q r ∧ LeftGauge G t r ∧
      ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
        q.small r x y ↔ q.small d x y := by
  obtain ⟨P,p⟩ := M.cartesian G.carrier G.carrier
  obtain ⟨r,v⟩ := M.relate P Q (M.env d) (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  have c (x y) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (q : Radius M) :
      q.small r x y ↔ q.small d x y := v.2 _ _ ((p _).mpr ⟨x,y,hx,hy,rfl⟩) (h.has q)
  refine ⟨r,?_,⟨g.top,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,c⟩
  · intro z hz
    obtain ⟨a,u,ha,hu,rfl⟩ := v.1 _ hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (p _).mp ha
    exact ⟨x,y,u,hx,hy,hu,rfl⟩
  · exact fun _ _ hx hy => (c _ _ hx hy _).mpr (g.bounded _ _ hx hy)
  · exact fun _ _ hx hy q s le hit => (c _ _ hx hy s).mpr
      (g.upper _ _ hx hy q s le ((c _ _ hx hy q).mp hit))
  · intro x y hx hy q hit
    obtain ⟨s,le,lt,e⟩ := g.rounded _ _ hx hy q ((c _ _ hx hy _).mp hit)
    exact ⟨s,le,lt,(c _ _ hx hy _).mpr e⟩
  · exact fun _ hx q => (c _ _ hx hx q).mpr (g.diag _ hx q)
  · intro x y hx hy ne
    obtain ⟨q,s,sum,no⟩ := g.separates _ _ hx hy ne
    exact ⟨q,s,sum,fun e => no ((c _ _ hx hy _).mp e)⟩
  · exact fun _ _ hx hy q e => (c _ _ hy hx _).mpr
      (g.symm _ _ hx hy q ((c _ _ hx hy _).mp e))
  · exact fun _ _ _ hx hy hz q s u sum e f => (c _ _ hx hz _).mpr
      (g.triangle _ _ _ hx hy hz q s u sum ((c _ _ hx hy _).mp e) ((c _ _ hy hz _).mp f))
  · exact fun _ _ _ ha hx hy q => (c _ _ hx hy q).trans ((g.left _ _ _ ha hx hy q).trans
      (c _ _ (product_mem G ha hx) (product_mem G ha hy) q).symm)
  · intro x hx q
    obtain ⟨U,hu,b⟩ := g.balls _ hx q
    exact ⟨U,hu,fun y => (b y).trans (and_congr_right fun hy => (c _ _ hx hy q).symm)⟩
  · intro x hx U hu xu
    obtain ⟨q,b⟩ := g.basis _ hx U hu xu
    exact ⟨q,fun y hy e => b _ hy ((c _ _ hx hy q).mp e)⟩

def SizeTopology (M : ZFCModel.{0}) (ω k A e t : M.obj) : Prop :=
  (∀ x y, M.mem x A → M.mem y A → x ≠ y →
    ∃ U V, M.mem U t ∧ M.mem V t ∧ M.mem x U ∧ M.mem y V ∧
      ∀ z, M.mem z U → ¬M.mem z V) ∧
  (∃ R, ∀ U, M.mem U t → M.mem e U → Refines M t R ω e U) ∧
  (∃ R, ∀ U, M.mem U t → ∀ x, M.mem x A → M.mem x U → Refines M t R k x U)

theorem dSizeTopology (M : ZFCModel.{0}) (ω k A e t : Nat) :
    M.D (fun s => SizeTopology M (s ω) (s k) (s A) (s e) (s t)) := by
  unfold SizeTopology Refines
  sets16410

def GuestFormula (M : ZFCModel.{0}) (O I two ω k Q A m e i d t : M.obj) :=
  M.sub A k ∧ Laws M A m e i ∧ Opens M O A m i t ∧ SizeTopology M ω k A e t ∧
    Clean M A Q d ∧ DistanceRules M O I two Q A m d ∧ BallRules M Q A d t

theorem dGuest (M : ZFCModel.{0}) (O I two ω k Q A m e i d t : Nat) :
    M.D (fun s => GuestFormula M (s O) (s I) (s two) (s ω) (s k) (s Q)
      (s A) (s m) (s e) (s i) (s d) (s t)) := by
  unfold GuestFormula
  exact (D.sub M A k).both ((dLaws M A m e i).both ((dOpens M O A m i t).both
    ((dSizeTopology M ω k A e t).both ((dClean M A Q d).both
      ((dDistance M O I two Q A m d).both (dBallRules M Q A d t))))))

structure Guest (k Q d t : M.obj) : Prop where
  subset : M.sub G.carrier k
  metric : Metrizable G t
  weight : WeightLE G t k
  clean : Clean M G.carrier Q d
  gauge : LeftGauge G t d

theorem guest_iff {Q d : M.obj} (h : Fractions M Q) :
    GuestFormula M M.empty M.one (frac (twoRadius M)) M.omega k Q
      G.carrier G.mul G.id G.inv d t ↔ Guest G k Q d t := by
  constructor
  · rintro ⟨s,_,o,⟨a,b,w⟩,clean,u,v⟩
    have top := (opens_iff G).mp o
    exact ⟨s,⟨top,a,b⟩,w,clean,rules_gauge G h top u v⟩
  · intro g
    exact ⟨g.subset,laws G,(opens_iff G).mpr g.gauge.top,
      ⟨g.metric.hausdorff,g.metric.atUnit,g.weight⟩,g.clean,gauge_rules G h g.gauge⟩

end IU1796.Ground
