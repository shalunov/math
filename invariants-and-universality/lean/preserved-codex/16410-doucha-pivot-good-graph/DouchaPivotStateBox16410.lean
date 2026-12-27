import DouchaRawPivotCore16410

/-! Literal model-bounded state space and the stage relation for the
flag-free pivot carrier. No serial fold or budget reserve is assumed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 93000000
set_option maxRecDepth 22000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def PackPivot (M : ZFCModel.{0}) (r q costs totals : M.obj) : M.obj :=
  M.ordered r (M.ordered q (M.ordered costs totals))

def RawPackPivot (M : ZFCModel.{0}) (p r q costs totals : M.obj) : Prop :=
  ∃ u v, p = M.ordered r u ∧ u = M.ordered q v ∧ v = M.ordered costs totals

theorem dRawPackPivot (M : ZFCModel.{0}) (p r q costs totals : Nat) :
    M.D (fun e => RawPackPivot M (e p) (e r) (e q) (e costs) (e totals)) := by
  unfold RawPackPivot
  sets16410

theorem raw_pack_pivot_iff {p r q costs totals : M.obj} :
    RawPackPivot M p r q costs totals ↔ p = PackPivot M r q costs totals :=
  ⟨by rintro ⟨_,_,h,rfl,rfl⟩; exact h,by rintro rfl; exact ⟨_,_,rfl,rfl,rfl⟩⟩

theorem pack_pivot_inj {r q costs totals r' q' costs' totals' : M.obj}
    (h : PackPivot M r q costs totals = PackPivot M r' q' costs' totals') :
    r = r' ∧ q = q' ∧ costs = costs' ∧ totals = totals' := by
  obtain ⟨a,h⟩ := ordered_inj h
  obtain ⟨b,h⟩ := ordered_inj h
  obtain ⟨c,d⟩ := ordered_inj h
  exact ⟨a,b,c,d⟩

structure PivotBox (M : ZFCModel.{0}) (n top A Q box : M.obj) : Prop where
  witness : ∃ rProd qProd cProd tProd, M.Product n A rProd ∧ M.Product top A qProd ∧
    M.Product n Q cProd ∧ M.Product top Q tProd ∧
    ∀ a, M.mem a box ↔ ∃ r q costs totals,
      M.sub r rProd ∧ M.sub q qProd ∧ M.sub costs cProd ∧ M.sub totals tProd ∧
      a = PackPivot M r q costs totals

private theorem map_sub_cartesian {a b f P : M.obj} (F : M.Map f a b) (hP : M.Product a b P) : M.sub f P := by
  intro x hx
  obtain ⟨i,in',eq⟩ := F.1 x hx
  exact (hP _).mpr ⟨_,_,in',(F.2 _ in').1,eq⟩

theorem pivot_box_exists (M : ZFCModel.{0}) (n top A Q : M.obj) : ∃ S, PivotBox M n top A Q S := by
  obtain ⟨RP,rp⟩ := M.cartesian n A
  obtain ⟨QP,qp⟩ := M.cartesian top A
  obtain ⟨CP,cp⟩ := M.cartesian n Q
  obtain ⟨TP,tp⟩ := M.cartesian top Q
  obtain ⟨CT,hCT⟩ := M.cartesian (M.power CP) (M.power TP)
  obtain ⟨QCT,hQCT⟩ := M.cartesian (M.power QP) CT
  obtain ⟨S,hS⟩ := M.cartesian (M.power RP) QCT
  refine ⟨S,RP,QP,CP,TP,rp,qp,cp,tp,fun a => ?_⟩
  constructor
  · intro h
    obtain ⟨r,u,hr,hu,e⟩ := (hS _).mp h
    obtain ⟨q,v,hq,hv,rfl⟩ := (hQCT _).mp hu
    obtain ⟨c,t,hc,ht,rfl⟩ := (hCT _).mp hv
    exact ⟨r,q,c,t,(M.laws.power_spec _ _).mp hr,(M.laws.power_spec _ _).mp hq,
      (M.laws.power_spec _ _).mp hc,(M.laws.power_spec _ _).mp ht,e⟩
  · rintro ⟨r,q,c,t,hr,hq,hc,ht,rfl⟩
    have a := (M.laws.power_spec _ _).mpr hr
    have b := (M.laws.power_spec _ _).mpr hq
    have d := (M.laws.power_spec _ _).mpr hc
    have e := (M.laws.power_spec _ _).mpr ht
    exact (hS _).mpr ⟨_,_,a,(hQCT _).mpr ⟨_,_,b,(hCT _).mpr ⟨_,_,d,e,rfl⟩,rfl⟩,rfl⟩

theorem PivotBox.covers {n top A Q S r q costs totals : M.obj}
    (X : PivotBox M n top A Q S) (R : M.Map r n A) (P : M.Map q top A)
    (C : M.Map costs n Q) (T : M.Map totals top Q) : M.mem (PackPivot M r q costs totals) S := by
  obtain ⟨_,_,_,_,rp,qp,cp,tp,h⟩ := X.witness
  exact (h _).mpr ⟨_,_,_,_,map_sub_cartesian R rp,map_sub_cartesian P qp,
    map_sub_cartesian C cp,map_sub_cartesian T tp,rfl⟩

def RawPivotStage (M : ZFCModel.{0})
    (B L R A mul id ib omega z one d e n top Q N space parent depth paths lo hi val x y l p stage packed : M.obj) : Prop :=
  ∃ r q costs totals, RawPackPivot M packed r q costs totals ∧
    RawPivotCore M B L R A mul id ib omega z one d e n top Q N space parent depth paths lo hi val x y
      l r p q costs totals ∧ RawFutureSimple M B id r z N depth paths lo hi stage

theorem dRawPivotStage (M : ZFCModel.{0})
    (B L R A mul id ib omega z one d e n top Q N space parent depth paths lo hi val x y l p stage packed : Nat) :
    M.D (fun s => RawPivotStage M (s B) (s L) (s R) (s A) (s mul) (s id) (s ib)
      (s omega) (s z) (s one) (s d) (s e) (s n) (s top) (s Q) (s N) (s space)
      (s parent) (s depth) (s paths) (s lo) (s hi) (s val) (s x) (s y)
      (s l) (s p) (s stage) (s packed)) := by
  unfold RawPivotStage
  iterate 4 apply D.some
  exact (dRawPackPivot M (packed+4) 3 2 1 0).both
    ((dRawPivotCore M (B+4) (L+4) (R+4) (A+4) (mul+4) (id+4) (ib+4) (omega+4) (z+4) (one+4)
      (d+4) (e+4) (n+4) (top+4) (Q+4) (N+4) (space+4) (parent+4) (depth+4) (paths+4) (lo+4) (hi+4)
      (val+4) (x+4) (y+4) (l+4) 3 (p+4) 2 1 0).both
      (dRawFutureSimple M (B+4) (id+4) 3 (z+4) (N+4) (depth+4) (paths+4) (lo+4) (hi+4) (stage+4)))

theorem raw_pivot_stage_iff {B L R U : GroupCode M}
    {d e n top Q N space parent depth paths lo hi val x y l p stage r q costs totals : M.obj}
    (hn : M.mem n M.omega) (eq : top = M.succ n) (base : M.sub B.carrier U.carrier) :
    RawPivotStage M B.carrier L.carrier R.carrier U.carrier U.mul U.id B.id M.omega M.empty M.one
      d e n top Q N space parent depth paths lo hi val x y l p stage (PackPivot M r q costs totals) ↔
    PivotCoreState M B L R U d e n Q N space parent depth paths lo hi val x y l r p q costs totals ∧
      (∀ v, M.mem v N → ¬M.mem v stage → LocalSimpleAt M B.carrier U.id r N depth paths lo hi v) := by
  constructor
  · rintro ⟨r',q',c',t',pack,raw,future⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := pack_pivot_inj (raw_pack_pivot_iff.mp pack)
    have C := (raw_pivot_core_iff hn eq base).mp raw
    exact ⟨C,(raw_future_simple_iff hn C.tree C.rightWord).mp future⟩
  · rintro ⟨C,future⟩
    exact ⟨r,q,costs,totals,raw_pack_pivot_iff.mpr rfl,(raw_pivot_core_iff hn eq base).mpr C,
      (raw_future_simple_iff hn C.tree C.rightWord).mpr future⟩

/-- An actual earlier pivot transports the simple-residue condition
on the still unprocessed suffix of the literal internal node ordinal.
No global assembly or assumed next transition graph is used. -/
theorem successor_raw_future_simple {B L R U : GroupCode M}
    {d e n Q N space parent depth paths lo hi val x y l r p costs old stage pat ps charge totals : M.obj}
    {bound : Radius M} (hn : M.mem n M.omega)
    (V : NarrowPivotContinuation M B L R U d e n Q N space parent depth paths lo hi val
      x y l r p costs old stage pat ps charge totals bound)
    (future : ∀ v, M.mem v N → ¬M.mem v stage → LocalSimpleAt M B.carrier U.id r N depth paths lo hi v) :
    RawFutureSimple M B.carrier U.id pat M.empty N depth paths lo hi (M.succ stage) := by
  apply (raw_future_simple_iff hn V.state.tree V.state.rightWord).mpr
  intro v vN f
  have nv : v ≠ stage := fun h => f ((M.mem_succ _ _).mpr (.inr h))
  exact V.futureSimple v vN nv (future v vN (fun h => f ((M.mem_succ _ _).mpr (.inl h))))

end IU16410.DouchaMixed
