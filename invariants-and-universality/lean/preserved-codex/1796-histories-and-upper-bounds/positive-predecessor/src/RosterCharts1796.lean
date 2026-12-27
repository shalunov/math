import InternalRoster1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

def ChartRule (M : ZFCModel.{0}) (Q A m e i d t w : M.obj) : Prop :=
  ∃ P F L, w = M.ordered F L ∧ M.Product A Q P ∧ M.Map F P t ∧ M.Map L P Q ∧
  (∀ x u z V, M.mem x A → M.mem u Q → z = M.ordered x u → M.atPair F z V →
    ∀ y, M.mem y V ↔ M.mem y A ∧ Test M d x y u) ∧
  ∀ a u z v, M.mem a A → M.mem u Q → z = M.ordered a u → M.atPair L z v →
    Control M A e m i d a u v

theorem dChartRule (M : ZFCModel.{0}) (Q A m e i d t w : Nat) :
    M.D (fun s => ChartRule M (s Q) (s A) (s m) (s e) (s i) (s d) (s t) (s w)) := by
  unfold ChartRule Control Test Mult
  repeat first | apply D.product | apply D.graph | apply D.atom | apply D.atPair |
    apply D.orderedEq | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every

def Chart (Q d t w : M.obj) : Prop :=
  ∃ P F L, w = M.ordered F L ∧ M.Product G.carrier Q P ∧ M.Map F P t ∧
    M.Map L P Q ∧ ExactBalls G d F ∧ Modulus G d L

variable {Q d w : M.obj}

theorem chart_iff (h : Fractions M Q) :
    ChartRule M Q G.carrier G.mul G.id G.inv d t w ↔ Chart G Q d t w := by
  constructor
  · rintro ⟨P,F,L,rfl,p,m,n,b,c⟩
    refine ⟨P,F,L,rfl,p,m,n,?_,?_⟩
    · intro x hx q y
      have key := prod_hit p hx (h.has q)
      exact (b x _ _ _ hx (h.has q) rfl (m.2 _ key).2 y).trans (and_congr_right' test_iff)
    · intro a ha q
      have key := prod_hit p ha (h.has q)
      obtain ⟨r,e⟩ := (h _).mp (n.2 _ key).1
      exact ⟨r,e.symm,(control_iff G ha q r).mp (c _ _ _ _ ha (h.has q) rfl
        (e.symm ▸ (n.2 _ key).2))⟩
  · rintro ⟨P,F,L,rfl,p,m,n,b,c⟩
    refine ⟨P,F,L,rfl,p,m,n,?_,?_⟩
    · rintro x u _ V hx hu rfl hit y
      obtain ⟨q,rfl⟩ := (h _).mp hu
      rw [← map_at m hit]
      exact (b x hx q y).trans (and_congr_right' test_iff.symm)
    · rintro a u _ v ha hu rfl hit
      obtain ⟨q,rfl⟩ := (h _).mp hu
      obtain ⟨r,e,f⟩ := c a ha q
      rw [← map_at n hit,e]
      exact (control_iff G ha q r).mpr f

theorem chart_exists (h : Fractions M Q) (g : LeftGauge G t d) :
    ∃ w, Chart G Q d t w := by
  obtain ⟨P,p⟩ := M.cartesian G.carrier Q
  obtain ⟨F,m,b⟩ := all_balls G g h p
  obtain ⟨L,n,c⟩ := all_moduli G g h p
  exact ⟨_,P,F,L,rfl,p,m,n,b,c⟩

def SelectChart (M : ZFCModel.{0}) (T Q z w : M.obj) : Prop :=
  ∃ A m e i d t a b c, a = M.ordered A e ∧ b = M.ordered a i ∧ c = M.ordered m d ∧
    z = M.ordered b c ∧ M.atPair T z t ∧ ChartRule M Q A m e i d t w

theorem dSelectChart (M : ZFCModel.{0}) (T Q z w : Nat) :
    M.D (fun s => SelectChart M (s T) (s Q) (s z) (s w)) := by
  unfold SelectChart
  repeat first | apply dChartRule | apply D.some | apply D.orderedEq | apply D.atPair | apply D.both

theorem chart_box (M : ZFCModel.{0}) (k Q : M.obj) :
    ∃ U, ∀ (H : GroupCode M) t d w, Guest H k Q d t → Chart H Q d t w → M.mem w U := by
  obtain ⟨A,a⟩ := M.cartesian k Q
  obtain ⟨B,b⟩ := M.cartesian A (M.power k)
  obtain ⟨C,c⟩ := M.cartesian A Q
  obtain ⟨U,u⟩ := M.cartesian (M.power B) (M.power C)
  refine ⟨U,?_⟩
  rintro H t d w g ⟨P,F,L,rfl,p,m,n,_⟩
  have sub : M.sub P A := by
    intro z hz
    obtain ⟨_,_,hx,hy,rfl⟩ := (p _).mp hz
    exact prod_hit a (g.subset _ hx) hy
  refine prod_hit u ((M.laws.power_spec _ _).mpr ?_) ((M.laws.power_spec _ _).mpr ?_)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := m.1 _ hz
    exact prod_hit b (sub _ hx) ((M.laws.power_spec _ _).mpr
      (fun _ hy => g.subset _ (g.metric.subsets _ (m.2 _ hx).1 _ hy)))
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := n.1 _ hz
    exact prod_hit c (sub _ hx) (n.2 _ hx).1

def Together (M : ZFCModel.{0}) (k Q Z T C : M.obj) : Prop :=
  ∃ U, M.Map C Z U ∧ ∀ (H : GroupCode M) d s, Guest H k Q d s →
    Chart H Q d s (M.app C (diagram H d)) ∧ M.app T (diagram H d) = s

theorem simultaneous {Z T : M.obj} (h : Fractions M Q) (r : Roster M k Q Z T) :
    ∃ C, Together M k Q Z T C := by
  obtain ⟨U,u⟩ := chart_box M k Q
  obtain ⟨R,c⟩ := M.relate Z U (push T (M.env Q))
    (fun s => SelectChart M (s 2) (s 3) (s 0) (s 1)) (by apply dSelectChart)
  change M.Rel Z U R (SelectChart M T Q) at c
  obtain ⟨C,m,j⟩ := ZFCModel.select c (fun z hz => by
    obtain ⟨H,d,eq,g⟩ := (r.2 z _).mpr ⟨hz,rfl⟩
    obtain ⟨w,b⟩ := chart_exists H h g.gauge
    exact ⟨w,u _ _ _ _ g b,H.carrier,H.mul,H.id,H.inv,d,_,_,_,_,rfl,rfl,rfl,eq,
      (r.1.2 _ hz).2,(chart_iff H h).mpr b⟩)
  refine ⟨C,U,m,fun H d s g => ?_⟩
  obtain ⟨hz,e⟩ := (r.2 _ _).mp ⟨H,d,rfl,g⟩
  obtain ⟨A,l,o,i,v,t,_,_,_,rfl,rfl,rfl,eq,zt,rule⟩ := j _ hz
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj eq
  have same := (map_at r.1 zt).symm.trans e
  subst t
  exact ⟨(chart_iff H h).mp rule,e⟩

end IU1796.Ground
