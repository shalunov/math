import PowerPair1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- Power-set bound for diagrams, also when K is the continuum. -/
theorem diagram_power {Q : M.obj} (q : M.AtMost Q M.omega) :
    ∃ Z, M.AtMost Z (M.power M.K) ∧ ∀ (H : GroupCode M) d s,
      Guest H M.K Q d s → M.mem (diagram H d) Z := by
  let k := M.K
  have hk := M.laws.K_spec.1
  have low : M.sub M.omega k := hk.1.1.1 _ (omega_lt_K M)
  have pow {C} (h : M.AtMost C k) : M.AtMost (M.power C) (M.power M.K) := power_mono h
  obtain ⟨A,a⟩ := M.cartesian k k
  obtain ⟨B,b⟩ := M.cartesian A k
  obtain ⟨C,c⟩ := M.cartesian A Q
  obtain ⟨T,r⟩ := M.cartesian (M.power k) k
  obtain ⟨U,p⟩ := M.cartesian T (M.power A)
  obtain ⟨V,w⟩ := M.cartesian (M.power B) (M.power C)
  obtain ⟨Z,z⟩ := M.cartesian U V
  have aa := square hk a
  have bb := prod_size hk b aa (M.refl_bound _)
  have cc := prod_size hk c aa (ZFCModel.trans q (sub_bound low))
  have tt := double_power r (M.refl_bound _) (power_low M)
  refine ⟨Z,double_power z (double_power p tt (pow aa)) (double_power w (pow bb) (pow cc)),?_⟩
  intro H d s h
  have sub := h.subset
  have inv : M.sub H.inv A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := H.unary.1 x hx
    exact prod_hit a (sub _ hy) (sub _ (inverse_mem H hy))
  have mul : M.sub H.mul B := by
    obtain ⟨P,hp,m⟩ := H.binary
    intro x hx
    obtain ⟨y,hy,rfl⟩ := m.1 _ hx
    obtain ⟨l,j,hl,hj,rfl⟩ := (hp _).mp hy
    exact prod_hit b (prod_hit a (sub _ hl) (sub _ hj)) (sub _ (m.2 _ hy).1)
  have dist : M.sub d C := by
    intro x hx
    obtain ⟨l,j,y,hl,hj,hy,rfl⟩ := h.clean _ hx
    exact prod_hit c (prod_hit a (sub _ hl) (sub _ hj)) hy
  exact prod_hit z (prod_hit p (prod_hit r ((M.laws.power_spec _ _).mpr sub) (sub _ H.unit_mem))
    ((M.laws.power_spec _ _).mpr inv))
    (prod_hit w ((M.laws.power_spec _ _).mpr mul) ((M.laws.power_spec _ _).mpr dist))


end IU1796.History
