import PatternOmission1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {d b n A B C : M.obj}

def Fits (M : ZFCModel.{0}) (d n A : M.obj) :=
  ∃ P, M.Product d A P ∧ M.AtMost P n

theorem Fits.smaller (u : Fits M d n A) (v : M.sub b d) : Fits M b n A := by
  obtain ⟨P,p,h⟩ := u
  obtain ⟨C,c⟩ := M.cartesian b A
  exact ⟨C,c,ZFCModel.trans (product_bound c p (sub_bound v) (M.refl_bound _)) h⟩

theorem fits_empty (M : ZFCModel.{0}) (d n : M.obj) : Fits M d n M.empty := by
  obtain ⟨C,c⟩ := M.cartesian d M.empty
  refine ⟨_,c,sub_bound ?_⟩
  intro x hx
  obtain ⟨_,_,_,h,_⟩ := (c _).mp hx
  exact (M.laws.empty_spec _ h).elim

theorem fits_single (u : M.sub d n) (x : M.obj) : Fits M d n (M.singleton x) := by
  obtain ⟨C,c⟩ := M.cartesian d (M.singleton x)
  obtain ⟨r,h⟩ := M.relate C n (M.env x)
    (fun s => s 0 = M.ordered (s 1) (s 2)) (by sets16410)
  change M.Rel C n r (fun z i => z = M.ordered i x) at h
  refine ⟨_,c,disjoint_codes h ?_ (fun _ _ _ _ _ _ e f => e.trans f.symm)⟩
  intro z hz
  obtain ⟨i,t,hi,ht,rfl⟩ := (c _).mp hz
  obtain rfl := (singleton_read _ _ _).mp ht
  exact ⟨i,u _ hi,rfl⟩

theorem compare_sets (M : ZFCModel.{0}) (A B : M.obj) :
    M.AtMost A B ∨ M.AtMost B A := by
  obtain ⟨a,ha,s⟩ := M.laws.choice A
  obtain ⟨b,hb,t⟩ := M.laws.choice B
  rcases ord_compare ha hb with e|e
  · exact .inr (ZFCModel.trans (small_of_equinum t) (ZFCModel.trans (sub_bound e) (sym_bound s)))
  exact .inl (ZFCModel.trans (small_of_equinum s)
    (ZFCModel.trans (sub_bound (hb.1 _ e)) (sym_bound t)))

theorem empty_one (M : ZFCModel.{0}) : M.mem M.empty M.one :=
  (M.mem_succ _ _).mpr (.inr rfl)

theorem one_two (M : ZFCModel.{0}) : M.mem M.one M.two :=
  (M.mem_succ _ _).mpr (.inr rfl)

theorem empty_two (M : ZFCModel.{0}) : M.mem M.empty M.two :=
  (M.mem_succ _ _).mpr (.inl (empty_one M))

theorem two_nat (M : ZFCModel.{0}) : M.mem M.two M.omega :=
  M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)

def DoubleRoom (M : ZFCModel.{0}) (d b : M.obj) :=
  M.sub d b ∧ ∃ P, M.Product d M.two P ∧ M.AtMost P b

theorem double_room (hd : M.mem d M.omega) : ∃ b, M.mem b M.omega ∧ DoubleRoom M d b := by
  obtain ⟨P,p⟩ := M.cartesian d M.two
  obtain ⟨b,hb,k⟩ := block_finite (finite_nat hd) (finite_nat (two_nat M)) p
  have le : M.AtMost d P := by
    obtain ⟨r,h⟩ := M.relate d P (M.env M.empty)
      (fun s => s 1 = M.ordered (s 0) (s 2)) (by sets16410)
    change M.Rel d P r (fun i z => z = M.ordered i M.empty) at h
    exact disjoint_codes h (fun _ hi => ⟨_,prod_hit p hi (empty_two M),rfl⟩)
      (fun _ _ _ _ _ _ u v => (ordered_inj (u.symm.trans v)).1)
  have a := small_of_equinum k
  refine ⟨_,hb,?_,_,p,a⟩
  rcases nat_count_order hd hb (ZFCModel.trans le a) with rfl|t
  · exact fun _ e => e
  exact M.omega_ord.2.1 _ hb _ t

end IU1796.Lower
