import CondCounts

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


theorem cc_positive (ca : VC M A a.val) {x : V} (hx : M.E x A) : Z ≺ a := by
  rcases h.st_lt_or Z a with r|r
  · exact r
  obtain ⟨f,lf⟩ := ca.2
  obtain ⟨y,yx⟩ := lf.2 _ hx
  exact (h.empty (r _ (h.app_mem lf.1.1 yx).1)).elim

theorem cc_tail (_nm : n ≼ m) :
    ∃ T t, M.Diff m.val n.val T ∧ VC M (h.space T M.two) (t : BN M).val ∧ Z ≺ t := by
  obtain ⟨T,e⟩ := h.sep m.val (fun x => ¬ M.E x n.val) (by zf_form)
  obtain ⟨t,ct⟩ := h.vc_count (h.df_space (h.df_sub (h.df_nat m.property)
    (B:=T) (fun _ z => ((e _).mp z).1)))
  obtain ⟨g,fg,_⟩ := h.const_fun T h.zero_bit
  exact ⟨T,t,e,ct,h.cc_positive ct (h.space_iff.mpr fg)⟩

def CRead (O A : V) (n : BN M) (U : V) :=
  M.Sub U (h.space n.val M.two) ∧ ∀ p x, M.IsFun p n.val M.two → M.E x h.tape →
    M.Sub p x → ¬ M.E x O → (M.E p U ↔ M.E x A)

theorem cc_lift (nm : n ≼ m) (e : M.Diff m.val n.val T)
    (ct : VC M (h.space T M.two) t.val)
    (sa : M.Sub A (h.space n.val M.two)) (ca : VC M A a.val) :
    ∃ B, VC M B (a ⊠ t).val ∧ ∀ y, M.E y B ↔ M.IsFun y m.val M.two ∧
      ∃ p, M.E p A ∧ M.Sub p y := by
  obtain ⟨B,eb⟩ := h.sep (h.space m.val M.two) (fun y => ∃ p, M.E p A ∧ M.Sub p y)
    (by unfold Sub; zf_form)
  have be (y) : M.E y B ↔ M.IsFun y m.val M.two ∧ ∃ p, M.E p A ∧ M.Sub p y :=
    (eb y).trans (and_congr h.space_iff Iff.rfl)
  have tm : M.Sub T m.val := fun _ u => ((e _).mp u).1
  have fa := h.df_sub (h.df_space (h.df_nat n.property)) sa
  have ft := h.df_space (h.df_sub (h.df_nat m.property) tm)
  have fb := h.df_sub (B:=B) (h.df_space (h.df_nat m.property)) (fun _ v => ((eb _).mp v).1)
  refine ⟨B,?_,be⟩
  let P := fun x y => ∃ p q, x = M.op p q ∧ M.Sub p y ∧ M.Sub q y
  have un {p q y} (a : M.E (M.op p q) (h.prod A (h.space T M.two))) (r : P (M.op p q) y) :
      M.IsFun p n.val M.two ∧ M.IsFun q T M.two ∧ M.Sub p y ∧ M.Sub q y := by
    obtain ⟨i,j,hi,hj,eq⟩ := h.prod_iff.mp a
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    obtain ⟨u,v,d,t⟩ := r
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp d
    exact ⟨h.space_iff.mp (sa _ hi),h.space_iff.mp hj,t⟩
  apply h.cc_transport (h.cc_prod fa ft ca ct) fb P (by unfold P Sub;zf_form) (by unfold P Sub;zf_form)
  · intro x hx
    obtain ⟨p,q,hp,hq,rfl⟩ := h.prod_iff.mp hx
    obtain ⟨y,fy,py,qy⟩ := h.dyadic_patch nm e (h.space_iff.mp (sa _ hp)) (h.space_iff.mp hq)
    exact ⟨y,(be _).mpr ⟨fy,p,hp,py⟩,p,q,rfl,py,qy⟩
  · intro y hy
    obtain ⟨fy,p,hp,py⟩ := (be _).mp hy
    obtain ⟨q,fq,qy⟩ := h.dyadic_restrict tm fy
    exact ⟨_,h.prod_iff.mpr ⟨_,_,hp,h.space_iff.mpr fq,rfl⟩,p,q,rfl,py,qy⟩
  · intro x y z hx hy hz xy xz
    obtain ⟨p,q,_,_,rfl⟩ := h.prod_iff.mp hx
    obtain ⟨fp,fq,py,qy⟩ := un hx xy
    obtain ⟨_,_,pz,qz⟩ := un hx xz
    exact h.split_eq e fp fq ((be _).mp hy).1 ((be _).mp hz).1 py qy pz qz
  intro x u y hx hu hy xy uy
  obtain ⟨p,q,_,_,rfl⟩ := h.prod_iff.mp hx
  obtain ⟨v,w,_,_,rfl⟩ := h.prod_iff.mp hu
  obtain ⟨fp,fq,py,qy⟩ := un hx xy
  obtain ⟨fv,fw,vy,wy⟩ := un hu uy
  have fy := ((be _).mp hy).1
  rw [h.dprice_sub_eq fp fv fy py vy,h.dprice_sub_eq fq fw fy qy wy]

theorem cc_read_lift (nm : n ≼ m) (e : M.Diff m.val n.val T)
    (ct : VC M (h.space T M.two) t.val) (r : h.CRead O A n U) (cu : VC M U u.val) :
    ∃ W, h.CRead O A m W ∧ VC M W (u ⊠ t).val := by
  obtain ⟨W,cw,w⟩ := h.cc_lift nm e ct r.1 cu
  refine ⟨W,⟨fun _ z => h.space_iff.mpr ((w _).mp z).1,?_⟩,cw⟩
  intro p x fp hx px no
  obtain ⟨q,fq,qp⟩ := h.dyadic_restrict nm fp
  rw [w,← r.2 _ _ fq hx (fun _ v => px _ (qp _ v)) no]
  constructor
  · rintro ⟨_,v,hv,vp⟩
    rwa [h.dprice_sub_eq fq (h.space_iff.mp (r.1 _ hv)) fp qp vp]
  exact fun z => ⟨fp,q,z,qp⟩

theorem cc_den_lift (nm : n ≼ m) (e : M.Diff m.val n.val T)
    (ct : VC M (h.space T M.two) t.val) (cd : VC M (h.space n.val M.two) d.val) :
    VC M (h.space m.val M.two) (d ⊠ t).val := by
  obtain ⟨W,cw,w⟩ := h.cc_lift nm e ct (fun _ r => r) cd
  have eq : W = h.space m.val M.two := h.ext fun p => by
    rw [w,h.space_iff]
    refine ⟨And.left,fun fp => ?_⟩
    obtain ⟨q,fq,qp⟩ := h.dyadic_restrict nm fp
    exact ⟨fp,q,h.space_iff.mpr fq,qp⟩
  rwa [eq] at cw


theorem cc_capacity (k : BN M) : Room M k.val (h.space k.val M.two) := by
  let P := fun x y => ∀ i, M.E i k.val → (M.App y i (M.succ M.zero) ↔ i = x) ∧
    (M.App y i M.zero ↔ ¬ i = x)
  have fn {x y} (hy : M.IsFun y k.val M.two) (p : P x y) {i v} (e : M.App y i v) :
      (i = x ∧ v = M.succ M.zero) ∨ (¬ i = x ∧ v = M.zero) := by
    have r := p _ (h.app_mem hy e).1
    by_cases a : i = x
    · exact .inl ⟨a,h.app_unique hy e (r.1.mpr a)⟩
    exact .inr ⟨a,h.app_unique hy e (r.2.mpr a)⟩
  apply h.room_rel P (by unfold P; zf_form)
  · intro x _
    obtain ⟨f,ff,ef⟩ := h.function k.val M.two
      (fun i v => (i = x ∧ v = M.succ M.zero) ∨ (¬ i = x ∧ v = M.zero)) (by zf_form) (by
        intro i _
        by_cases a : i = x
        · exact ⟨_,h.one_bit,.inl ⟨a,rfl⟩,fun _ _ u => (u.resolve_right (fun e => e.1 a)).2⟩
        exact ⟨_,h.zero_bit,.inr ⟨a,rfl⟩,fun _ _ u => (u.resolve_left (fun e => a e.1)).2⟩)
    refine ⟨_,h.space_iff.mpr ff,?_,?_⟩
    · intro i hi
      have ne := h.succ_ne_zero (i:=M.zero)
      rw [ef,ef]
      exact ⟨⟨fun u => (u.2.2.resolve_right (fun e => ne e.2)).1,
        fun a => ⟨hi,h.one_bit,.inl ⟨a,rfl⟩⟩⟩,fun u => (u.2.2.resolve_left (fun e => ne e.2.symm)).1,
        fun a => ⟨hi,h.zero_bit,.inr ⟨a,rfl⟩⟩⟩
    intro y hy p
    have fy := h.space_iff.mp hy
    have sub : M.Sub y f := by
      intro z hz
      obtain ⟨i,v,hi,hv,rfl⟩ := fy.1 _ hz
      exact (ef i v).mpr ⟨hi,hv,fn fy p hz⟩
    exact h.dprice_sub_eq fy ff ff sub (fun _ r => r)
  exact fun x _ _ hx _ p q => (q x hx).1.mp ((p x hx).1.mpr rfl)

theorem cc_price (k : BN M) (cap : h.PrefixCap k.val h.tape O)
    (cd : VC M (h.space n.val M.two) d.val) :
    ∃ Q q, VC M Q (q : BN M).val ∧ k ⊠ q ≼ d ∧
    ∀ p, M.E p Q ↔ M.IsFun p n.val M.two ∧ ∀ x, M.E x h.tape → M.Sub p x → M.E x O := by
  obtain ⟨Q,eq⟩ := h.sep (h.space n.val M.two)
    (fun p => ∀ x, M.E x h.tape → M.Sub p x → M.E x O) (by unfold Sub; zf_form)
  have mem := fun p => (eq p).trans (and_congr h.space_iff Iff.rfl)
  have fq := h.df_sub (B:=Q) (h.df_space (h.df_nat n.property)) fun _ u => ((eq _).mp u).1
  obtain ⟨q,cq⟩ := h.vc_count fq
  have fk := h.df_space (h.df_nat k.property)
  obtain ⟨t,ct⟩ := h.vc_count fk
  have le : k ≼ t := by
    obtain ⟨g,lg⟩ := ct.2
    exact h.ballot_le.mp (h.room_join (h.cc_capacity k) (h.coin_inverse lg.1 lg.2))
  exact ⟨Q,q,cq,st_trans (h.vm_mono q le) ((h.cc_room (h.cc_prod fk fq ct cq) cd).mp
    (h.dprice_iff.mp (cap.2.2 _ n.property Q mem))),mem⟩

end
end IU872.ZF.Ops.Model
