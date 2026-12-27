import UniversalSigned16410

/-! Internal nets indexed by positive rational codes, directed toward zero. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

theorem tiny (q : Radius M) : ∃ a b : Radius M, a.sum a b ∧ b.le q := by
  obtain ⟨_,D⟩ := dyadic_denominators (M := M)
  obtain ⟨i,hi,_,le,_⟩ := dyadic_radius_coinitial D M.laws.infinity.1.1 q
  let a := dyadicRadius D (M.succ i) (M.laws.infinity.1.2 i hi)
  obtain ⟨b,s⟩ := radius_sum_exists a a
  exact ⟨a,b,s,exact_radius_compare_trans (dyadic_sum_le_prev D hi b s) le⟩

theorem rmin (q r : Radius M) : ∃ t : Radius M, t.le q ∧ t.le r := by
  rcases radius_le_total q r with h|h
  · exact ⟨q,price_refl _,h⟩
  · exact ⟨r,h,price_refl _⟩

theorem pad_price (D : MetricCuts G d) {a b : Radius M} (le : a.le b) (lt : ¬b.le a) :
    ∃ t : Radius M, ∀ x y u v, M.mem x G.carrier → M.mem y G.carrier →
      M.mem u G.carrier → M.mem v G.carrier → a.small d x y →
      t.small d x u → t.small d y v → b.small d u v := by
  obtain ⟨r,s,ar,sb⟩ := radius_positive_slack b a le lt
  obtain ⟨t,h,tt,hr⟩ := tiny r
  obtain ⟨l,at'⟩ := radius_sum_exists a t
  obtain ⟨m,lt'⟩ := radius_sum_exists l t
  obtain ⟨n,ah⟩ := radius_sum_exists a h
  have mb := exact_radius_compare_trans (price_assoc at' tt lt' ah).1
    (exact_radius_compare_trans (price_mono_right hr ah ar) sb)
  refine ⟨t,?_⟩
  intro x y u v hx hy hu hv xy xu yv
  have xv := D.triangle _ _ _ hx hy hv _ _ _ at' xy yv
  exact D.upper _ _ hu hv _ _ mb (D.symm _ _ hv hu _
    (D.triangle _ _ _ hv hx hu _ _ _ lt' (D.symm _ _ hx hv _ xv) xu))

theorem mul_control (D : MetricCuts G d)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (hu : M.mem u G.carrier) (hv : M.mem v G.carrier)
    {a b q : Radius M} (sum : a.sum a b) (le : b.le q)
    (p : a.small d x u) (r : a.small d y v) :
    q.small d (G.prod x y) (G.prod u v) :=
  D.upper _ _ (product_mem G hx hy) (product_mem G hu hv) _ _ le
    (D.triangle _ _ _ (product_mem G hx hy) (product_mem G hu hy) (product_mem G hu hv)
      _ _ _ sum ((D.right _ _ _ hy hx hu _).mp p) ((D.left _ _ _ hu hy hv _).mp r))

theorem inv_control (D : MetricCuts G d) (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    {a : Radius M} (p : a.small d x y) : a.small d (G.inverse x) (G.inverse y) := by
  have ix := (G.unary.2 _ hx).1
  have iy := (G.unary.2 _ hy).1
  have h := (D.left _ _ _ ix hy hx _).mp (D.symm _ _ hx hy _ p)
  unfold GroupCode.prod at h
  rw [(G.inv_law x hx).1] at h
  have k := (D.right _ _ _ iy (product_mem G ix hy) G.unit_mem _).mp h
  unfold GroupCode.prod at k
  rw [G.assoc _ _ _ ix hy iy,(G.inv_law y hy).2,(G.unit_law _ ix).2,(G.unit_law _ iy).1] at k
  exact k

def EventuallyR (P : Radius M → Prop) : Prop :=
  ∃ a : Radius M, ∀ r : Radius M, r.le a → P r

theorem EventuallyR.and {P R : Radius M → Prop} (h : EventuallyR P) (g : EventuallyR R) :
    EventuallyR (fun r => P r ∧ R r) := by
  obtain ⟨a,p⟩ := h
  obtain ⟨b,s⟩ := g
  obtain ⟨t,ta,tb⟩ := rmin a b
  exact ⟨t,fun r l => ⟨p _ (exact_radius_compare_trans l ta),s _ (exact_radius_compare_trans l tb)⟩⟩

theorem EventuallyR.imp {P R : Radius M → Prop} (h : EventuallyR P) (g : ∀ r, P r → R r) :
    EventuallyR R := by
  obtain ⟨a,p⟩ := h
  exact ⟨a,fun r l => g r (p _ l)⟩

theorem EventuallyR.hit {P : Radius M → Prop} (h : EventuallyR P) : ∃ r, P r := by
  obtain ⟨a,p⟩ := h
  exact ⟨a,p _ (price_refl _)⟩

def atR (u : M.obj) (a : Radius M) : M.obj := M.app u (rc a)

def CauchyR (G : GroupCode M) (d Q u : M.obj) : Prop :=
  M.Map u Q G.carrier ∧ ∀ q : Radius M, ∃ a : Radius M, ∀ r s : Radius M,
    r.le a → s.le a → q.small d (atR u r) (atR u s)

def LimSmall (d u v : M.obj) (q : Radius M) : Prop :=
  ∃ a : Radius M, a.le q ∧ ¬q.le a ∧ EventuallyR (fun r => a.small d (atR u r) (atR v r))

theorem rc_mem (P : M.Product M.omega M.omega Q) (r : Radius M) : M.mem (rc r) Q :=
  (P _).mpr ⟨_,_,r.numNat,r.denNat,rfl⟩

theorem CauchyR.val (h : CauchyR G d Q u) (P : M.Product M.omega M.omega Q)
    (r : Radius M) : M.mem (atR u r) G.carrier := (h.1.2 _ (rc_mem P r)).1

end IU16410.DouchaMixed
