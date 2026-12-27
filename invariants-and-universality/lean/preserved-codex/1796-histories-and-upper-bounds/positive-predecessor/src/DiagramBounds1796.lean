import GuestFormula1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

def tuple (M : ZFCModel.{0}) (A m e i d : M.obj) :=
  M.ordered (M.ordered (M.ordered A e) i) (M.ordered m d)

def diagram (d : M.obj) := tuple M G.carrier G.mul G.id G.inv d

theorem tuple_inj {A m e i d B n u j r : M.obj}
    (eq : tuple M A m e i d = tuple M B n u j r) :
    A = B ∧ m = n ∧ e = u ∧ i = j ∧ d = r := by
  obtain ⟨p,q⟩ := ordered_inj eq
  obtain ⟨a,b⟩ := ordered_inj p
  exact ⟨(ordered_inj a).1,(ordered_inj q).1,(ordered_inj a).2,b,(ordered_inj q).2⟩

theorem prod_size {A B P : M.obj} (hk : M.InfiniteCard k) (p : M.Product A B P)
    (u : M.AtMost A k) (v : M.AtMost B k) : M.AtMost P k := by
  obtain ⟨_,s⟩ := M.cartesian k k
  exact ZFCModel.trans (product_bound p s u v) (square hk s)

theorem prod_hit {A B P x y : M.obj} (p : M.Product A B P) (hx : M.mem x A)
    (hy : M.mem y B) : M.mem (M.ordered x y) P := (p _).mpr ⟨x,y,hx,hy,rfl⟩

theorem diagram_box {Q κ : M.obj} (hk : M.InfiniteCard k) (u : M.Next k κ)
    (v : M.Equinum (M.power k) κ) (q : M.AtMost Q M.omega) :
    ∃ Z, M.AtMost Z κ ∧ ∀ (H : GroupCode M) d s, Guest H k Q d s → M.mem (diagram H d) Z := by
  have low : M.sub M.omega k := hk.2.elim
    (fun e => e.symm ▸ (show M.sub M.omega M.omega from fun _ h => h)) (hk.1.1.1 _)
  have ht : M.InfiniteCard κ := ⟨u.1,.inr (hk.2.elim (fun e => e ▸ u.2.1)
    (u.1.1.1 _ u.2.1 _))⟩
  have pow {C} (h : M.AtMost C k) : M.AtMost (M.power C) κ :=
    ZFCModel.trans (power_mono h) (small_of_equinum v)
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
  have tt := prod_size ht r (small_of_equinum v) (sub_bound (u.1.1.1 _ u.2.1))
  refine ⟨Z,prod_size ht z (prod_size ht p tt (pow aa)) (prod_size ht w (pow bb) (pow cc)),?_⟩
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

end IU1796.Ground
