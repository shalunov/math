import CondLift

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


theorem cc_scatter (fu : h.DFin U) (cu : VC M U u.val) (cv : VC M W v.val)
    (cq : VC M Q q.val) (le : ∀ p, M.E p U → M.E p W ∨ M.E p Q) :
    u ≼ v ⊞ q := by
  obtain ⟨X,ex⟩ := h.sep U (fun p => M.E p W) (by zf_form)
  obtain ⟨Y,ey⟩ := h.sep U (fun p => ¬ M.E p W) (by zf_form)
  have fx := h.df_sub (B:=X) fu fun _ e => ((ex _).mp e).1
  have fy := h.df_sub (B:=Y) fu fun _ e => ((ey _).mp e).1
  obtain ⟨x,cx⟩ := h.vc_count fx
  obtain ⟨y,cy⟩ := h.vc_count fy
  have part : VPart M U X Y := by
    constructor
    · intro p
      rw [ex,ey]
      exact ⟨fun e => (Classical.em (M.E p W)).elim (fun a => .inl ⟨e,a⟩)
        (fun a => .inr ⟨e,a⟩),fun t => t.elim And.left And.left⟩
    exact fun _ e f => ((ey _).mp f).2 ((ex _).mp e).2
  rw [h.vc_eq cu (h.vc_union fx part cx cy)]
  refine h.st_add_le (h.vc_le cx cv fun _ e => ((ex _).mp e).2) (h.vc_le cy cq ?_)
  exact fun _ e => (le _ ((ey _).mp e).1).resolve_left ((ey _).mp e).2

theorem cc_shift (cu : VC M U u.val) (cv : VC M W v.val)
    (r : h.CRead O A n U) (s : h.CRead P A n W)
    (cq : VC M Q q.val) (oc : M.Sub O C) (pc : M.Sub P C)
    (e : ∀ p, M.E p Q ↔ M.IsFun p n.val M.two ∧ ∀ x, M.E x h.tape → M.Sub p x → M.E x C) :
    u ≼ v ⊞ q := by
  apply h.cc_scatter (h.df_sub (h.df_space (h.df_nat n.property)) r.1) cu cv cq
  intro p hp
  by_cases a : M.E p W
  · exact .inl a
  have fp := h.space_iff.mp (r.1 _ hp)
  refine .inr ((e _).mpr ⟨fp,?_⟩)
  intro x hx px
  apply Classical.byContradiction
  intro nc
  exact a ((s.2 p x fp hx px (fun y => nc (pc _ y))).mpr
    ((r.2 p x fp hx px (fun y => nc (oc _ y))).mp hp))

def CBound (r a u b v d : BN M) := (r ⊠ a) ⊠ u ≼ (r ⊠ b) ⊠ v ⊞ d

def cprice (r a b : BN M) := S ((r ⊞ r) ⊠ (a ⊞ b))

def CLe (a : BN M) (A : V) (b : BN M) (B : V) :=
  ∀ r (n d : BN M) O U W u v, h.PrefixCap (h.cprice r a b).val h.tape O →
    VC M (h.space n.val M.two) (d : BN M).val →
    h.CRead O A (n : BN M) U → VC M U (u : BN M).val →
    h.CRead O B n W → VC M W (v : BN M).val → h.CBound r a u b v d

theorem cc_stable (u1 : u ≼ x ⊞ q) (u2 : y ≼ v ⊞ q)
    (bill : (r ⊞ r) ⊠ (a ⊞ b) ⊠ q ≼ d)
    (le : h.CBound (r ⊞ r) a x b y d) : h.CBound r a u b v d := by
  let t := r ⊞ r
  have w (p : BN M) {i j} (e : i ≼ j ⊞ q) :
      t ⊠ p ⊠ i ≼ t ⊠ p ⊠ j ⊞ t ⊠ p ⊠ q := by
    rw [← h.vm_dis,h.vm_comm _ i,h.vm_comm _ (j ⊞ q)]
    exact h.vm_mono _ e
  have bd : t ⊠ a ⊠ q ⊞ t ⊠ b ⊠ q ≼ d := by
    rw [← h.vm_sum,← h.vm_dis]
    exact bill
  have e : t ⊠ a ⊠ u ≼ t ⊠ b ⊠ v ⊞ d ⊞ d := by
    refine st_trans (w a u1) (st_trans ((h.st_mono _).mpr le) ?_)
    refine st_trans ((h.st_mono _).mpr ((h.st_mono _).mpr (w b u2))) ?_
    rw [h.st_assoc,h.st_assoc,h.st_assoc,h.st_comm d,h.st_comm (t ⊠ b ⊠ q) (t ⊠ a ⊠ q ⊞ d),
      h.st_assoc (t ⊠ a ⊠ q),h.st_comm d,← h.st_assoc (t ⊠ a ⊠ q)]
    exact (h.st_left _).mpr ((h.st_mono d).mpr bd)
  have dbl (p : BN M) : t ⊠ p = (r ⊠ p) ⊞ (r ⊠ p) := h.vm_sum _ _ _
  rw [dbl,dbl,h.vm_sum,h.vm_sum,h.st_assoc (r ⊠ b ⊠ v ⊞ r ⊠ b ⊠ v), h.st_swap (r ⊠ b ⊠ v) (r ⊠ b ⊠ v) d d] at e
  rcases h.st_lt_or (r ⊠ b ⊠ v ⊞ d) (r ⊠ a ⊠ u) with c|c
  · exact (h.st_not c ((h.st_mono (r ⊠ a ⊠ u)).mp
      (st_trans e ((h.st_left _).mpr (h.st_le c))))).elim
  exact c


theorem cc_compare (cap : h.PrefixCap (h.cprice r a b).val h.tape O)
    (cd : VC M (h.space n.val M.two) d.val) (ra : h.CRead O A n U) (cu : VC M U u.val)
    (rb : h.CRead O B n W) (cv : VC M W v.val)
    (cap' : h.PrefixCap (h.cprice r a b).val h.tape P)
    (cd' : VC M (h.space m.val M.two) e.val) (sa : h.CRead P A m X) (cx : VC M X x.val)
    (sb : h.CRead P B m Y) (cy : VC M Y y.val)
    (le : h.CBound (r ⊞ r) a x b y e) : h.CBound r a u b v d := by
  obtain ⟨l,hl,nl,ml⟩ := h.take_max n.property m.property
  let z : BN M := ⟨l,hl⟩
  change n ≼ z at nl
  change m ≼ z at ml
  obtain ⟨T,t,et,ct,pt⟩ := h.cc_tail (n:=n) (m:=z) nl
  obtain ⟨J,j,ej,cj,_⟩ := h.cc_tail (n:=m) (m:=z) ml
  have dt := h.cc_den_lift nl et ct cd
  have dj := h.cc_den_lift ml ej cj cd'
  obtain ⟨U',ru,cU⟩ := h.cc_read_lift nl et ct ra cu
  obtain ⟨W',rw,cW⟩ := h.cc_read_lift nl et ct rb cv
  obtain ⟨X',rx,cX⟩ := h.cc_read_lift ml ej cj sa cx
  obtain ⟨Y',ry,cY⟩ := h.cc_read_lift ml ej cj sb cy
  obtain ⟨C,cp,oc,pc⟩ := h.cap_pair ((r ⊞ r) ⊠ (a ⊞ b)).property cap cap'
  obtain ⟨Q,q,cq,bd,eq⟩ := h.cc_price _ cp (n:=z) dt
  have u1 := h.cc_shift cU cX ru rx cq oc pc eq
  have u2 := h.cc_shift cY cW ry rw cq pc oc eq
  have le' := h.vm_mono j le
  rw [h.vm_sum _ e j,h.vm_assoc _ x,h.vm_assoc _ y,← h.vc_eq dt dj] at le'
  have fin := h.cc_stable u1 u2 bd le'
  unfold CBound at fin ⊢
  rw [← h.vm_assoc _ u,← h.vm_assoc _ v,← h.vm_sum] at fin
  exact h.vm_cancel pt fin

theorem cc_intro (samples : ∀ r k : BN M,
    ∃ n d : BN M, ∃ O U W, ∃ u v : BN M, h.PrefixCap k.val h.tape O ∧
    VC M (h.space n.val M.two) d.val ∧ h.CRead O A n U ∧ VC M U u.val ∧
    h.CRead O B n W ∧ VC M W v.val ∧ h.CBound r a u b v d) : h.CLe a A b B := by
  intro r n d O U W u v cap cd ra cu rb cv
  obtain ⟨m,e,P,X,Y,x,y,cp,ce,sa,cx,sb,cy,le⟩ := samples (r ⊞ r) (h.cprice r a b)
  exact h.cc_compare cap cd ra cu rb cv cp ce sa cx sb cy le

theorem cc_weaken (c : h.PrefixCap l.val h.tape O) (kl : k ≼ l) :
    h.PrefixCap k.val h.tape O :=
  h.cap_smaller c kl (h.cap_open c) (fun _ e => e)

theorem cc_expand (r : h.CRead O A n U) (op : M.Sub O P) : h.CRead P A n U :=
  ⟨r.1,fun _ _ f x p no => r.2 _ _ f x p (fun e => no (op _ e))⟩

theorem cc_read_up (r : h.CRead O A n U) (nm : n ≼ m) : ∃ W, h.CRead O A m W := by
  obtain ⟨T,t,et,ct,_⟩ := h.cc_tail nm
  obtain ⟨u,cu⟩ := h.vc_count (h.df_sub (h.df_space (h.df_nat n.property)) r.1)
  obtain ⟨W,w,_⟩ := h.cc_read_lift nm et ct r cu
  exact ⟨W,w⟩

theorem cc_combine (ca : h.PrefixCap (S k).val h.tape O) (ra : h.CRead O A n U)
    (cb : h.PrefixCap (S k).val h.tape P) (rb : h.CRead P B m W) :
    ∃ C, ∃ l : BN M, ∃ X Y, h.PrefixCap k.val h.tape C ∧ h.CRead C A l X ∧ h.CRead C B l Y := by
  obtain ⟨C,c,u,v⟩ := h.cap_pair k.property ca cb
  obtain ⟨X,x⟩ := h.cc_read_up ra (h.st_grow n m)
  obtain ⟨Y,y⟩ := h.cc_read_up rb (show m ≼ n ⊞ m by rw [h.st_comm];exact h.st_grow _ _)
  exact ⟨C,_,X,Y,c,h.cc_expand x u,h.cc_expand y v⟩

end
end IU872.ZF.Ops.Model
