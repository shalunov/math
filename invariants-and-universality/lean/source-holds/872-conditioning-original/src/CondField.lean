import CondPanels

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 12000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d e f g i j k l n m z p q r s t u v w x y : BN M}
local infixl:70 " ⊠ " => h.vmul
local instance : Std.Associative h.stakeAdd := ⟨h.st_assoc⟩
local instance : Std.Commutative h.stakeAdd := ⟨h.st_comm⟩
local instance : Std.Associative h.vmul := ⟨h.vm_assoc⟩
local instance : Std.Commutative h.vmul := ⟨h.vm_comm⟩
local instance : Trans (stakeLe (M:=M)) (stakeLe (M:=M)) (stakeLe (M:=M)) := ⟨st_trans⟩
variable {A B C D F G H I K L O Q R X Y U W J T P E' Z' : V}
include h


variable {i' j' m' n' x' y' z' u' v' : V}

variable {N W' K' R' l' : V}

def CStable (P I O n : V) := ∀ i x y, M.E i I → M.E x h.tape → M.E y h.tape →
  ¬ M.E x O → ¬ M.E y O → M.Same n x y → (M.App P i x ↔ M.App P i y)

theorem cc_common (ready : h.CReady) (P : V) (fi : h.DFin I) (k : BN M) :
    ∃ O n, M.E n M.N ∧ h.PrefixCap k.val h.tape O ∧ h.CStable P I O n := by
  obtain ⟨T,tab⟩ := h.cap_table
  let A := fun J => ∀ k, M.E k M.N → ∃ O n, M.E n M.N ∧ M.App T k O ∧ h.CStable P J O n
  suffices a : A I by
    obtain ⟨O,n,hn,c,w⟩ := a _ k.property
    exact ⟨O,n,hn,((tab _ _).mp c).2,w⟩
  refine h.df_ind fi A (by unfold A CStable Same;zf_form) ?_ ?_
  · intro j hj
    exact ⟨M.zero,_,h.ind.1,(tab _ _).mpr ⟨hj,h.cap_nothing _⟩,
      fun _ _ _ e => (h.empty e).elim⟩
  intro B i D ih _ add j hj
  have hs := h.ind.2 _ hj
  obtain ⟨O,n,hn,c,w⟩ := ih _ hs
  obtain ⟨X,e⟩ := h.sep h.tape (fun x => M.App P i x) (by zf_form)
  obtain ⟨Q,m,U,cq,r⟩ := ready X (fun _ v => ((e _).mp v).1) ⟨_,hs⟩
  obtain ⟨F,cf,of',qf⟩ := h.cap_pair hj ((tab _ _).mp c).2 cq
  obtain ⟨l,hl,nl,ml⟩ := h.take_max hn m.property
  refine ⟨F,l,hl,(tab _ _).mpr ⟨hj,cf⟩,?_⟩
  intro v x y vd tx ty ox oy s
  rcases (add _).mp vd with b|rfl
  · exact w _ _ _ b tx ty (fun v => ox (of' _ v)) (fun v => oy (of' _ v)) (same_cut s nl)
  obtain ⟨p,fp,px⟩ := h.dyadic_restrict (h.nat_props m.property).1 (h.space_iff.mp tx)
  have py : M.Sub p y := by
    intro z hz
    obtain ⟨a,b,ha,_,rfl⟩ := fp.1 _ hz
    exact (s _ (ml _ ha) _).mp (px _ hz)
  have xy := (r.2 _ _ fp tx px (fun v => ox (qf _ v))).symm.trans
    (r.2 _ _ fp ty py (fun v => oy (qf _ v)))
  exact ⟨fun v => ((e _).mp (xy.mp ((e _).mpr ⟨tx,v⟩))).2,
    fun v => ((e _).mp (xy.mpr ((e _).mpr ⟨ty,v⟩))).2⟩

theorem cc_joint_stable (ready : h.CReady) (P Q : V) (fi : h.DFin I) (k l : BN M) :
    ∃ O, ∃ n : BN M, l ≼ n ∧ h.PrefixCap k.val h.tape O ∧
      h.CStable P I O n.val ∧ h.CStable Q I O n.val := by
  obtain ⟨U,i,hi,cu,u⟩ := h.cc_common ready P fi (S k)
  obtain ⟨V',j,hj,cv,v⟩ := h.cc_common ready Q fi (S k)
  obtain ⟨O,co,uo,vo⟩ := h.cap_pair k.property cu cv
  obtain ⟨d,hd,di,dj⟩ := h.take_max hi hj
  obtain ⟨n,hn,dl,dn⟩ := h.take_max l.property hd
  refine ⟨O,⟨n,hn⟩,dl,co,?_,?_⟩
  · exact fun _ _ _ b x y a c s => u _ _ _ b x y (fun v => a (uo _ v)) (fun v => c (uo _ v))
      (same_cut s (fun _ e => dn _ (di _ e)))
  exact fun _ _ _ b x y a c s => v _ _ _ b x y (fun z => a (vo _ z)) (fun z => c (vo _ z))
    (same_cut s (fun _ e => dn _ (dj _ e)))


structure CField (I P O : V) (n : BN M) (B : V) : Prop where
  func : M.IsFun B I (M.pow (h.space n.val M.two))
  readback : ∀ i U p x, M.App B i U → M.IsFun p n.val M.two → M.E x h.tape → M.Sub p x →
    ¬ M.E x O → (M.E p U ↔ M.App P i x)
  extendsOn : ∀ i U p, M.App B i U → M.E p U →
    ∃ x, M.E x h.tape ∧ M.Sub p x ∧ ¬ M.E x O ∧ M.App P i x
  disjoint : ∀ i j U W p, M.App B i U → M.App B j W → M.E p U → M.E p W → i = j

theorem cc_field (stable : h.CStable P I O n.val)
    (un : ∀ i j x, M.App P i x → M.App P j x → i = j) : ∃ B, h.CField I P O n B := by
  let A := fun i p => ∃ x, M.E x h.tape ∧ M.Sub p x ∧ ¬ M.E x O ∧ M.App P i x
  let R := fun i U => ∀ p, M.E p U ↔ M.E p (h.space n.val M.two) ∧ A i p
  obtain ⟨B,fb,e⟩ := h.function I (M.pow (h.space n.val M.two)) R (by unfold R A Sub;zf_form) (by
    intro i _
    obtain ⟨U,u⟩ := h.sep (h.space n.val M.two) (A i) (by unfold A Sub;zf_form)
    exact ⟨U,h.pow.mpr (fun _ v => ((u _).mp v).1),u,fun _ _ d =>
      h.ext fun _ => (d _).trans (u _).symm⟩)
  have r (i U p x) (app : M.App B i U) (fp : M.IsFun p n.val M.two)
      (hx : M.E x h.tape) (px : M.Sub p x) (no : ¬ M.E x O) : M.E p U ↔ M.App P i x := by
    obtain ⟨hi,_,eq⟩ := (e _ _).mp app
    rw [eq]
    refine ⟨?_,fun z => ⟨h.space_iff.mpr fp,x,hx,px,no,z⟩⟩
    rintro ⟨_,y,hy,py,q,t⟩
    exact (stable _ _ _ hi hy hx q no (h.v_word fp hy hx py px)).mp t
  refine ⟨B,fb,r,fun _ _ _ a v => (((e _ _).mp a).2.2 _ |>.mp v).2,?_⟩
  intro i j U W p u w a b
  obtain ⟨hp,x,hx,px,no,t⟩ := (((e _ _).mp u).2.2 _).mp a
  exact un _ _ _ t ((r _ _ _ _ w (h.space_iff.mp hp) hx px no).mp b)

theorem cc_field_same (f : h.CField I P O n B) (g : h.CField I Q O n D)
    (eq : ∀ i x, M.E x h.tape → ¬ M.E x H → (M.App P i x ↔ M.App Q i x))
    (oh : M.Sub O H)
    (q : ∀ p, M.E p X ↔ M.IsFun p n.val M.two ∧
      ∀ x, M.E x h.tape → M.Sub p x → M.E x H)
    (u : M.App B i' U) (w : M.App D i' W) : VSame M X U W := by
  intro p np
  by_cases fp : M.IsFun p n.val M.two
  · have ex : ∃ x, M.E x h.tape ∧ M.Sub p x ∧ ¬ M.E x H := by
      apply Classical.byContradiction
      intro no
      exact np ((q _).mpr ⟨fp,fun x hx px => Classical.byContradiction fun v => no ⟨x,hx,px,v⟩⟩)
    obtain ⟨x,hx,px,nx⟩ := ex
    have no : ¬ M.E x O := fun z => nx (oh _ z)
    exact (f.readback _ _ _ _ u fp hx px no).trans
      ((eq _ _ hx nx).trans (g.readback _ _ _ _ w fp hx px no).symm)
  exact ⟨fun v => (fp (h.space_iff.mp (h.pow.mp (h.app_mem f.func u).2 _ v))).elim,
    fun v => (fp (h.space_iff.mp (h.pow.mp (h.app_mem g.func w).2 _ v))).elim⟩

end
end IU872.ZF.Ops.Model
