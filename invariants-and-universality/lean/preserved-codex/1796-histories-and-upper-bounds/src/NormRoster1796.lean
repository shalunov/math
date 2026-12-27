import NormRecords1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w P a κ T U p : M.obj}

theorem record_box (next : M.Next M.K κ)
    (eq : M.Equinum (M.power M.K) κ) (small : Below M R) :
    ∃ B, M.AtMost B κ ∧ ∀ (H : GroupCode M) σ d, M.sub H.carrier M.K →
      Action H R σ → M.Map d H.carrier R → M.mem (recordAt H σ d) B := by
  have hk := M.laws.K_spec.1
  have ht : M.InfiniteCard κ := ⟨next.1,.inr (hk.2.elim (fun e => e ▸ next.2.1)
    (next.1.1.1 _ next.2.1 _))⟩
  have pow {C} (h : M.AtMost C M.K) : M.AtMost (M.power C) κ :=
    ZFCModel.trans (power_mono h) (small_of_equinum eq)
  obtain ⟨A,a⟩ := M.cartesian M.K M.K
  obtain ⟨B,b⟩ := M.cartesian A M.K
  obtain ⟨C,c⟩ := M.cartesian R M.K
  obtain ⟨D,o⟩ := M.cartesian C M.K
  obtain ⟨L,l⟩ := M.cartesian M.K R
  obtain ⟨V,v⟩ := M.cartesian (M.power M.K) M.K
  obtain ⟨Y,y⟩ := M.cartesian V (M.power A)
  obtain ⟨I,i⟩ := M.cartesian (M.power D) (M.power L)
  obtain ⟨J,j⟩ := M.cartesian (M.power B) I
  obtain ⟨Z,z⟩ := M.cartesian Y J
  have k := M.refl_bound M.K
  have ab := square hk a
  have dy := prod_size hk o (prod_size hk c small.le k) k
  have ls := prod_size hk l k small.le
  have left := prod_size ht y (prod_size ht v (small_of_equinum eq)
    (sub_bound (next.1.1.1 _ next.2.1))) (pow ab)
  have right := prod_size ht j (pow (prod_size hk b ab k)) (prod_size ht i (pow dy) (pow ls))
  refine ⟨Z,prod_size ht z left right,?_⟩
  intro H σ d sub act norm
  have inv : M.sub H.inv A := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := H.unary.1 _ hx
    exact prod_hit a (sub _ hu) (sub _ (inverse_mem H hu))
  have mul : M.sub H.mul B := by
    obtain ⟨_,r,m⟩ := H.binary
    intro x hx
    obtain ⟨u,hu,rfl⟩ := m.1 _ hx
    obtain ⟨x,y',hx',hy,rfl⟩ := (r _).mp hu
    exact prod_hit b (prod_hit a (sub _ hx') (sub _ hy)) (sub _ (m.2 _ hu).1)
  have scale : M.sub σ D := by
    obtain ⟨_,r,m⟩ := act
    intro x hx
    obtain ⟨u,hu,rfl⟩ := m.1 _ hx
    obtain ⟨x,y',hx',hy,rfl⟩ := (r _).mp hu
    exact prod_hit o (prod_hit c hx' (sub _ hy)) (sub _ (m.2 _ hu).1)
  have len : M.sub d L := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := norm.1 _ hx
    exact prod_hit l (sub _ hu) (norm.2 _ hu).1
  exact prod_hit z (prod_hit y (prod_hit v ((M.laws.power_spec _ _).mpr sub) (sub _ H.unit_mem))
    ((M.laws.power_spec _ _).mpr inv)) (prod_hit j ((M.laws.power_spec _ _).mpr mul)
      (prod_hit i ((M.laws.power_spec _ _).mpr scale) ((M.laws.power_spec _ _).mpr len)))

theorem norm_roster (gch : M.GCH) (c : Coefficients M Q R f g w) (e : Exponent M Q R T U p f P)
    (small : Below M R) (ha : M.mem a R) :
    ∃ Z, M.AtMost Z (M.power M.K) ∧ Records M Q R f g w P a Z := by
  obtain ⟨_,next,eq⟩ := gch _ M.laws.K_spec.1
  obtain ⟨B,size,box⟩ := record_box next eq small
  obtain ⟨Z,z⟩ := M.cut B
    (push M.K (push Q (push R (push f (push g (push w (push P (M.env a))))))))
    (fun s => RecordFormula M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0))
    (by apply dRecordFormula)
  refine ⟨Z,ZFCModel.trans (sub_bound (fun _ hz => ((z _).mp hz).1))
    (ZFCModel.trans size (sym_bound eq)),fun u => ⟨fun h =>
      (record_iff c e ha).mp ((z _).mp h).2,?_⟩⟩
  intro h
  refine (z _).mpr ⟨?_,(record_iff c e ha).mpr h⟩
  obtain ⟨H,σ,d,rfl,l,n,_⟩ := h
  exact box H σ d l n.action n.norm.norm

end IU1796.History
