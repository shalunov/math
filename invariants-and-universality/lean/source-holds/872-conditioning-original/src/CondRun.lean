import CondMax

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

variable {P' W' R' K' N B' D' : V}

theorem cc_max_price (ct : VC M (h.space (S k).val M.two) t.val)
    (fb : M.IsFun B I (M.pow (h.space n.val M.two))) (kj : S k ≼ j)
    (co : h.PrefixCap j.val h.tape A) (cd : VC M (h.space n.val M.two) d.val)
    (pr : (h.cdozen ⊞ h.cdozen) ⊠ t ≼ j) (sq : j ⊠ q ≼ d)
    (max : h.CMax B D I Q K s q) (l : BN M) :
    ∃ O, h.PrefixCap k.val h.tape O ∧ M.Sub A O ∧
      ∀ p x i U W, M.E x h.tape → ¬ M.E x O → M.Sub p x → M.E i I →
        M.App B i U → M.App D i W → M.E p U → ¬ M.E p Q →
          VLive M K l.val U W (s ⊠ s).val p := by
  obtain ⟨X,r,e,cr,le⟩ := max l
  have bd : t ⊠ r ≼ d := by
    rw [h.vm_comm]
    refine st_trans (h.vm_mono t le) (st_trans ?_ (st_trans (h.vm_mono q pr) sq))
    rw [h.vm_assoc,h.vm_comm q,h.vm_assoc]
    exact fun _ v => v
  have sx : M.Sub X (h.space n.val M.two) := by
    intro p hp
    obtain ⟨i,_,U,W,a,b,u,_,_⟩ := (e p).mp hp
    exact h.pow.mp (h.app_mem fb a).2 _ u
  have fx := h.df_sub (h.df_space (h.df_nat n.property)) sx
  have price := h.dprice_iff.mpr ((h.cc_room
    (h.cc_prod (h.df_space (h.df_nat (S k).property)) fx ct cr) cd).mpr bd)
  obtain ⟨P,cp,p⟩ := h.coin_prefix_price n.property sx price
  obtain ⟨O,c,ao,po⟩ := h.cap_pair k.property (h.cc_weaken co kj) cp
  refine ⟨O,c,ao,?_⟩
  intro z x i U W hx no zx hi a b u nq
  exact Classical.byContradiction fun bad =>
    no (po _ (p _ hx z ((e z).mpr ⟨i,hi,U,W,a,b,u,nq,bad⟩) zx))

theorem cc_clock (l n : BN M) :
    ∃ H, ∀ j i : BN M, S j ⊞ i = l → ∀ p, M.E p (h.space n.val M.two) →
      (M.App H i.val p ↔ M.App p j.val (M.succ M.zero)) := by
  obtain ⟨H,_,e⟩ := h.graph M.N (h.space n.val M.two) (fun i p =>
    ∃ j, M.E j M.N ∧ M.AddTrace (M.succ j) i l.val ∧ M.App p j (M.succ M.zero))
      (by unfold AddTrace;zf_form)
  refine ⟨H,?_⟩
  intro j i eq p hp
  rw [e]
  refine ⟨?_,fun u => ⟨i.property,hp,_,j.property,by rw [← eq];exact h.st_trace (S j) i,u⟩⟩
  rintro ⟨_,_,v,hv,tr,a⟩
  have r : S j ⊞ i = S (⟨v,hv⟩ : BN M) ⊞ i :=
    eq.trans (Subtype.ext (h.st_val (S ⟨v,hv⟩) i tr))
  rw [h.st_comm (S j),h.st_comm (S _)] at r
  have w := h.st_cancel r
  have z : j = (⟨v,hv⟩ : BN M) := h.st_antisymm
    (h.st_ss.mp (by rw [w];exact fun _ v => v))
    (h.st_ss.mp (by rw [w];exact fun _ v => v))
  rw [z]
  exact a


def CRun (R R' I P P' : V) (k m l t r z : BN M) :=
  ∃ n d s : BN M, ∃ B D O Q H T L K B',
    l ≼ n ∧ VC M (h.space n.val M.two) d.val ∧ h.VScale d s ∧
    h.PrefixCap k.val h.tape O ∧
    h.CField I P B' n B ∧ h.CField I P' B' n D ∧
    h.CFit R I B B' m.val l.val r t d ∧ h.CFit R' I D B' m.val l.val r t d ∧
    (∀ j i : BN M, S j ⊞ i = l → ∀ p, M.E p (h.space n.val M.two) →
      (M.App H i.val p ↔ M.App p j.val (M.succ M.zero))) ∧
    VFees M (h.space n.val M.two) Q s.val T ∧
    VQuotes M (h.space n.val M.two) T s.val L ∧ VPaths M (h.space n.val M.two) L H K ∧
    (∀ i A D e x, VLive M K (M.succ i) A D e x → VTransit M L H K i A D e x) ∧
    (∀ A D (e : BN M) x, VLive M K M.zero A D e.val x → Z ≺ e) ∧
    ∀ x p, M.E x h.tape → ¬ M.E x O → M.IsFun p n.val M.two → M.Sub p x →
      ¬ M.E x B' ∧ ¬ M.E p Q ∧
        ∃ i U W, M.E i I ∧ M.App B i U ∧ M.App D i W ∧ M.E p U ∧ M.E p W ∧
          VLive M K z.val U W (s ⊠ s).val p

theorem cc_run (bits : h.CBits L) (ready : h.CReady)
    (cf : h.CForecast F W L R K) (cg : h.CForecast G W' L R' K')
    (fi : h.DFin I) (ff : M.IsFun J C I)
    (panel : h.CPanel F W L R C I J m.val l.val t P)
    (panel' : h.CPanel G W' L R' C I J m.val l.val t P')
    (ext : ∀ x, M.E x C ↔ M.E x h.tape ∧ ¬ M.E x A)
    (cw : VC M (h.space (S k).val M.two) v.val) (kj : S k ≼ j)
    (pr : (h.cdozen ⊞ h.cdozen) ⊠ v ≼ j) (ca : h.PrefixCap (S j).val h.tape A)
    (r z : BN M) : h.CRun R R' I P P' k m l t r z := by
  let hq := h.cprice r Z t
  obtain ⟨O,n,ln,cap,p,q⟩ := h.cc_joint_stable ready P P' fi (S j ⊞ hq) l
  have hc : h.PrefixCap hq.val h.tape O :=
    h.cc_weaken cap (by rw [h.st_comm (S j)];exact h.st_grow _ _)
  obtain ⟨B,b⟩ := h.cc_field p panel.unique
  obtain ⟨D,d⟩ := h.cc_field q panel'.unique
  obtain ⟨U,u,au,ou⟩ := h.cap_pair j.property ca (h.cc_weaken cap (h.st_grow _ _))
  have fx := h.df_space (h.df_nat n.property)
  obtain ⟨a,cd⟩ := h.vc_count fx
  obtain ⟨Q,q,cq,price,e⟩ := h.cc_price j u (n:=n) cd
  obtain ⟨H,clock⟩ := h.cc_clock l n
  obtain ⟨w,s,cw',sc,T,all⟩ := h.finite_variance fx Q
  obtain rfl := h.vc_eq cd cw'
  obtain ⟨_,ctrl⟩ := all H
  have both (i x) (hx : M.E x h.tape) (no : ¬ M.E x U) :
      M.App P i x ↔ M.App P' i x := by
    have xC := (ext _).mpr ⟨hx,fun v => no (au _ v)⟩
    exact (panel.agree i x xC).trans (panel'.agree i x xC).symm
  obtain ⟨L',K'',quotes,paths,step,base,max⟩ := h.cc_aggregate b d fi cq sc.1
    (fun _ _ _ a t => h.cc_field_same b d both ou e a t) (h.finite_maximal fx cd sc ctrl)
  obtain ⟨Y,cy,uy,good⟩ := h.cc_max_price cw b.func kj u cd pr price max z
  refine ⟨n,a,s,B,D,Y,Q,H,T,L',K'',O,ln,cd,sc,cy,b,d,
    h.cc_fit bits panel b ln hc cd cf.score,h.cc_fit bits panel' d ln hc cd cg.score,
    clock,ctrl.1,quotes,paths,step,base,?_⟩
  intro x p hx no fp px
  have nu := fun c => no (uy x c)
  have nx := fun c => nu (ou x c)
  have nq := fun v => nu (((e _).mp v).2 _ hx px)
  have xc := (ext _).mpr ⟨hx,fun v => nu (au _ v)⟩
  obtain ⟨i,hi,xi,_⟩ := ff.2 _ xc
  obtain ⟨X,_,ix,_⟩ := b.func.2 _ hi
  obtain ⟨Y',_,iy,_⟩ := d.func.2 _ hi
  have px' := (b.readback _ _ _ _ ix fp hx px nx).mpr ((panel.agree i _ xc).mpr xi)
  have py' := (d.readback _ _ _ _ iy fp hx px nx).mpr ((panel'.agree i _ xc).mpr xi)
  exact ⟨nx,nq,i,X,Y',hi,ix,iy,px',py',good _ _ _ _ _ hx no px hi ix iy px' nq⟩


def CPredict (F G W W' L R R' : V) :=
  ∀ k : BN M, ∃ m : BN M, ∀ l t : BN M, ∃ I C J P Q, h.DFin I ∧ M.IsFun J C I ∧
    h.CPanel F W L R C I J m.val l.val t P ∧ h.CPanel G W' L R' C I J m.val l.val t Q ∧
      ∀ r z : BN M, h.CRun R R' I P Q k m l t r z

theorem cc_predict (bits : h.CBits L) (ready : h.CReady)
    (cf : h.CForecast F W L R K) (cg : h.CForecast G W' L R' K')
    (all : ∀ k, M.E k M.N → ∃ O C m, h.PrefixCap k h.tape O ∧
      (∀ x, M.E x C ↔ M.E x h.tape ∧ ¬ M.E x O) ∧ M.E m M.N ∧
      ∀ l, M.E l M.N → ∀ t : BN M, h.CPanels F G W W' L R R' C m l t) :
    h.CPredict F G W W' L R R' := by
  intro k
  obtain ⟨v,cv⟩ := h.vc_count (h.df_space (h.df_nat (S k).property))
  let j := S k ⊞ (h.cdozen ⊞ h.cdozen) ⊠ v
  have pr : (h.cdozen ⊞ h.cdozen) ⊠ v ≼ j := by
    unfold j
    rw [h.st_comm (S k)]
    exact h.st_grow _ _
  obtain ⟨A,C,m,ca,e,hm,a⟩ := all _ (S j).property
  refine ⟨⟨m,hm⟩,?_⟩
  intro l t
  obtain ⟨I,J,P,Q,fi,ff,p,q,_⟩ := a _ l.property t
  exact ⟨I,C,J,P,Q,fi,ff,p,q,h.cc_run (m:=⟨m,hm⟩) (l:=l) bits ready cf cg fi ff p q e cv
    (h.st_grow _ _) pr ca⟩


end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
open Ops.Model

theorem conditional_maximal {V : Type u} {E : V → V → Prop} (z : ZFAD E) {F G W Y : V}
    (f : z.model.TapeLusin W F) (g : z.model.TapeLusin Y G)
    (eq : ∀ x u v, z.ops.App F x u → z.ops.App G x v → z.model.SameDegree u v) :
    ∃ L R K S J, z.model.CBits L ∧ z.model.CForecast F W L R K ∧
      z.model.CForecast G Y L S J ∧ z.model.CPredict F G W Y L R S := by
  obtain ⟨L,b⟩ := z.model.cc_bits
  obtain ⟨R,K,S,J,c,d,a⟩ := z.paired_conditioning f g eq L
  exact ⟨L,R,K,S,J,b,c,d,z.model.cc_predict b z.comparison_ready c d a⟩

end IU872.ZF.ZFAD
