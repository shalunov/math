import ChartPrefix16410

/-! One bounded alphabet of all realized prefix nodes. Covers every
internally k-generated signed diagram along a compatible branch.
This count works unchanged at singular cardinals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {k F W d e i j f g x : M.obj}

def LabelAt (M : ZFCModel.{0}) (d i x : M.obj) : Prop :=
  ∃ A b, A = M.succ i ∧ x = M.ordered i b ∧ Slice M A d b

theorem dLabelAt (M : ZFCModel.{0}) (d i x : Nat) :
    M.D (fun u => LabelAt M (u d) (u i) (u x)) := by
  unfold LabelAt
  repeat first | apply dSlice | apply D.some | apply D.both | apply D.succEq | apply D.orderedEq

def PrefixNodes (M : ZFCModel.{0}) (k F W : M.obj) : Prop :=
  ∀ x, M.mem x W ↔ ∃ d i, M.mem d F ∧ M.mem i k ∧ LabelAt M d i x

theorem prefix_nodes (M : ZFCModel.{0}) (k F : M.obj) : ∃ W, PrefixNodes M k F W := by
  obtain ⟨P,p⟩ := M.cartesian k (M.power (M.sUnion F))
  obtain ⟨W,w⟩ := M.cut P (push F (M.env k))
    (fun s => ∃ d i, M.mem d (s 1) ∧ M.mem i (s 2) ∧ LabelAt M d i (s 0))
    (by repeat first | apply dLabelAt | apply D.atom | apply D.some | apply D.both)
  refine ⟨W,?_⟩
  intro x
  rw [w]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨d,i,df,ik,_,b,rfl,rfl,r⟩ := h
  exact (p _).mpr ⟨_,_,ik,(M.laws.power_spec _ _).mpr
    (fun z hz => (M.laws.union_spec _ _).mpr ⟨d,df,((r z).mp hz).1⟩),rfl⟩

theorem succ_scope {k i : M.obj} (hk : M.Ordinal k) (hi : M.mem i k) : M.sub (M.succ i) k :=
  fun _ hx => ((M.mem_succ _ _).mp hx).elim (hk.1 _ hi _) (fun e => e.symm ▸ hi)

theorem prefix_count (T : SignedGroupChart M k) (gch : M.GCH) (hk : M.InfiniteCard k)
    (unc : M.mem M.omega k) (charts : ∀ d, M.mem d F → ExactDomain T.group d)
    (nodes : PrefixNodes M k F W) : M.AtMost W k := by
  obtain ⟨R,r⟩ := M.relate k W (M.env k) (fun s => ∃ b, s 1 = M.ordered (s 0) b) (by sets16410)
  change M.Rel k W R (fun i x => ∃ b, x = M.ordered i b) at r
  refine cover_bound (r := R) hk (M.refl_bound k) ?_ ?_
  · intro x xw
    obtain ⟨_,i,_,hi,_,b,_,eq,_⟩ := (nodes _).mp xw
    exact ⟨_,hi,(r.2 _ _ hi xw).mpr ⟨b,eq⟩⟩
  intro i hi X H
  obtain ⟨S⟩ := signed_chart_exists (M.succ i)
  obtain ⟨D,hD,small⟩ := sublevel_cut_bound gch hk unc hi S
  obtain ⟨a,z⟩ := M.relate X D (M.env i) (fun s => s 0 = M.ordered (s 2) (s 1)) (by sets16410)
  change M.Rel X D a (fun x b => x = M.ordered i b) at z
  refine ZFCModel.trans (disjoint_codes z ?_ (fun _ _ _ _ _ _ u v => u.trans v.symm)) small
  intro x hx
  obtain ⟨h,b⟩ := (H x).mp hx
  obtain ⟨u,rfl⟩ := (r.2 _ _ hi h).mp b
  obtain ⟨d,_,hd,_,_,_,rfl,eq,w⟩ := (nodes _).mp h
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  exact ⟨_,(hD _).mpr (slice_domain T S (succ_scope hk.1.1 hi) (charts d hd) w),rfl⟩

structure Branch (M : ZFCModel.{0}) (k W d f : M.obj) : Prop where
  graph : M.Map f k W
  read : ∀ i, M.mem i k → LabelAt M d i (M.app f i)

theorem branch_exists (nodes : PrefixNodes M k F W) (hd : M.mem d F) :
    ∃ f, Branch M k W d f := by
  obtain ⟨R,r⟩ := M.relate k W (M.env d) (fun s => LabelAt M (s 2) (s 0) (s 1)) (dLabelAt M 5 0 1)
  change M.Rel k W R (LabelAt M d) at r
  obtain ⟨f,g,l⟩ := select r (fun i hi => by
    obtain ⟨b,p⟩ := slice_exists M (M.succ i) d
    have h : LabelAt M d i (M.ordered i b) := ⟨_,_,rfl,rfl,p⟩
    exact ⟨_,(nodes _).mpr ⟨d,i,hd,hi,h⟩,h⟩)
  exact ⟨f,g,l⟩

theorem Branch.index_eq (H : Branch M k W d f) (K : Branch M k W e g)
    (hi : M.mem i k) (hj : M.mem j k) (eq : M.app f i = M.app g j) : i = j := by
  obtain ⟨_,_,_,a,_⟩ := H.read _ hi
  obtain ⟨_,_,_,b,_⟩ := K.read _ hj
  exact (ordered_inj (a.symm.trans (eq.trans b))).1

theorem Branch.inj (H : Branch M k W d f) : M.InjOn f k :=
  fun _ _ hi hj eq => H.index_eq H hi hj eq

theorem Branch.agree_earlier (H : Branch M k W d f) (K : Branch M k W e g)
    (hk : M.Ordinal k) (hi : M.mem i k) (ji : M.mem j i) (eq : M.app f i = M.app g i) :
    M.app f j = M.app g j := by
  have hj := hk.1 i hi j ji
  obtain ⟨_,a,rfl,fa,sa⟩ := H.read _ hi
  obtain ⟨_,b,rfl,gb,sb⟩ := K.read _ hi
  have same := (ordered_inj (fa.symm.trans (eq.trans gb))).2
  subst b
  obtain ⟨_,c,rfl,fc,sc⟩ := H.read _ hj
  obtain ⟨_,z,rfl,gz,sz⟩ := K.read _ hj
  have sub : M.sub (M.succ j) (M.succ i) :=
    fun _ u => (M.mem_succ _ _).mpr (.inl (succ_scope (ord_mem hk hi) ji _ u))
  rw [fc,gz,slice_unique (slice_nested sub sc sa) (slice_nested sub sz sb)]

theorem Branch.agree_diagram (H : Branch M k W d f) (K : Branch M k W e g)
    (hi : M.mem i k) (eq : M.app f i = M.app g i) (onLevel : TestOver M (M.succ i) x) :
    M.mem x d ↔ M.mem x e := by
  obtain ⟨_,a,rfl,fa,sa⟩ := H.read _ hi
  obtain ⟨_,b,rfl,gb,sb⟩ := K.read _ hi
  have same := (ordered_inj (fa.symm.trans (eq.trans gb))).2
  subst b
  exact ((sa x).trans (and_iff_left onLevel)).symm.trans ((sb x).trans (and_iff_left onLevel))

theorem prefix_roster (T : SignedGroupChart M k) (gch : M.GCH) (hk : M.InfiniteCard k)
    (unc : M.mem M.omega k) :
    ∃ F W, (∀ d, M.mem d F ↔ ExactDomain T.group d ∧ MetricCuts T.group d) ∧
      PrefixNodes M k F W ∧ M.AtMost W k ∧ ∀ d, M.mem d F → ∃ f, Branch M k W d f := by
  obtain ⟨D,r⟩ := all_diagrams T.group
  obtain ⟨A,n⟩ := prefix_nodes M k D
  exact ⟨D,A,r,n,prefix_count T gch hk unc (fun _ h => ((r _).mp h).1) n,fun _ h => branch_exists n h⟩
end IU16410.DouchaMixed
