import CondHorizon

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

theorem cc_uniform_fail (ck : h.ClosedIn K) (_sa : M.Sub A h.tape)
    (loc : CLocal M K A)
    (label : ∀ i, M.E i M.N → ∃ l, M.E l M.N ∧ ∀ x y, M.E x K → M.E y K →
      M.Same l x y → (M.App F i x ↔ M.App F i y))
    (ex : ∀ x, M.E x A → ∃ i, M.E i M.N ∧ M.App F i x)
    (up : ∀ i j x, M.E i M.N → M.E j M.N → M.Sub i j → M.App F i x → M.App F j x) :
    ∃ j, M.E j M.N ∧ ∀ x, M.E x K → M.E x A → M.App F j x := by
  obtain ⟨D,_,e⟩ := h.graph M.N K (fun j x => M.E x A ∧ ¬ M.App F j x) (by zf_form)
  apply Classical.byContradiction
  intro no
  obtain ⟨x,tx,late⟩ := h.dyadic_compact_tape D (fun _ _ v => ck.1 _ ((e _ _).mp v).2.1) (by
    intro i hi
    apply Classical.byContradiction
    intro miss
    exact no ⟨i,hi,fun y yk ya => Classical.byContradiction fun ny =>
      miss ⟨y,(e _ _).mpr ⟨hi,yk,ya,ny⟩⟩⟩)
  have xk : M.E x K := by
    apply Classical.byContradiction
    intro nx
    obtain ⟨i,hi,d⟩ := ck.2 _ tx nx
    obtain ⟨_,_,_,_,v,s⟩ := late _ hi _ hi
    exact d _ (ck.1 _ ((e _ _).mp v).2.1) s ((e _ _).mp v).2.1
  obtain ⟨l,hl,r⟩ := loc
  obtain ⟨_,_,_,_,dx,sx⟩ := late _ hl _ hl
  obtain ⟨_,yk,ya,_⟩ := (e _ _).mp dx
  obtain ⟨n,hn,w⟩ := ex x ((r _ _ xk yk sx).mpr ya)
  obtain ⟨p,hp,b⟩ := label _ hn
  obtain ⟨j,z,hj,nj,d,t⟩ := late _ hp _ hn
  obtain ⟨_,zk,_,f⟩ := (e _ _).mp d
  exact f (up n j z hn hj nj ((b _ _ xk zk t).mp w))


end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
open Ops.Model
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 7000000

theorem cc_continuity {F k : V} (hk : E k z.ops.N)
    (up : ∀ i j x, E i z.ops.N → E j z.ops.N → z.ops.Sub i j → z.ops.App F i x → z.ops.App F j x)
    (small : ∀ i, E i z.ops.N → ∃ O, z.model.PrefixCap (z.ops.succ k) z.model.tape O ∧
      ∀ x, E x z.model.tape → ¬ E x O → ¬ z.ops.App F i x) :
    ∃ O, z.model.PrefixCap k z.model.tape O ∧
      ∀ x, E x z.model.tape → ¬ E x O → ∀ i, E i z.ops.N → ¬ z.ops.App F i x := by
  let h := z.model
  let M := z.ops
  have hs := h.ind.2 _ hk
  have ht := h.ind.2 _ hs
  let P := fun i O => ∃ l, E l M.N ∧ ∀ x y, E x h.tape → E y h.tape → ¬ E x O → ¬ E y O →
    M.Same l x y → (M.App F i x ↔ M.App F i y)
  obtain ⟨Q,cq,label⟩ := z.prefix_spill ht P (by unfold P Ops.Same;zf_form) (by
    intro i l hi sum
    obtain ⟨_,hl,_,u⟩ := h.add_total ht hi
    obtain rfl := u _ sum
    obtain ⟨A,e⟩ := h.sep h.tape (fun x => M.App F i x) (by zf_form)
    obtain ⟨O,n,U,c,r⟩ := z.comparison_ready A (fun _ v => ((e _).mp v).1) ⟨_,h.ind.2 _ hl⟩
    obtain ⟨K,ck,out⟩ := h.closed_out (h.cap_open c)
    obtain ⟨j,hj,d⟩ := h.cc_local r ck (fun _ v => ((out _).mp v).2)
    refine ⟨O,c,j,hj,?_⟩
    intro x y hx hy nx ny s
    have w := d x y ((out _).mpr ⟨hx,nx⟩) ((out _).mpr ⟨hy,ny⟩) s
    exact ⟨fun v => ((e _).mp (w.mp ((e _).mpr ⟨hx,v⟩))).2,
      fun v => ((e _).mp (w.mpr ((e _).mpr ⟨hy,v⟩))).2⟩)
  obtain ⟨A,e⟩ := h.sep h.tape (fun x => ∃ i, E i M.N ∧ M.App F i x) (by zf_form)
  have sa : M.Sub A h.tape := fun _ v => ((e _).mp v).1
  obtain ⟨O,n,U,c,r⟩ := z.comparison_ready A sa ⟨_,ht⟩
  obtain ⟨B,cb,ob,qb⟩ := h.cap_pair hs c cq
  obtain ⟨K,ck,out⟩ := h.closed_out (h.cap_open cb)
  have loc := h.cc_local (h.cc_expand r ob) ck (fun _ v => ((out _).mp v).2)
  obtain ⟨j,hj,g⟩ := h.cc_uniform_fail (F:=F) ck sa loc (by
    intro i hi
    obtain ⟨D,d,l,hl,p⟩ := label _ hi
    exact ⟨l,hl,fun _ _ x y s => p _ _ (ck.1 _ x) (ck.1 _ y)
      (fun v => ((out _).mp x).2 (qb _ (d _ v))) (fun v => ((out _).mp y).2 (qb _ (d _ v))) s⟩)
    (fun _ v => ((e _).mp v).2) up
  obtain ⟨D,cd,s⟩ := small _ hj
  obtain ⟨Y,cy,by',dy⟩ := h.cap_pair hk cb cd
  exact ⟨Y,cy,fun x hx ny i hi v => s _ hx (fun q => ny (dy _ q))
    (g _ ((out _).mpr ⟨hx,fun q => ny (by' _ q)⟩) ((e _).mpr ⟨hx,i,hi,v⟩))⟩

end IU872.ZF.ZFAD
