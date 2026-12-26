import CondRecords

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

variable {N W' D' K' R' B' J' L' l' : V}

def CLink (M : Ops V) (F m x y : V) :=
  M.Same m x y ∧ ∃ u, M.App F x u ∧ M.App F y u

omit h in
theorem cc_link_flip (e : CLink M F m' x' y') : CLink M F m' y' x' := by
  obtain ⟨s,u,xu,yu⟩ := e
  exact ⟨same_flip s,u,yu,xu⟩

theorem cc_link_join (f : M.IsFun F W h.tape) (e : CLink M F m' x' y')
    (d : CLink M F m' y' z') : CLink M F m' x' z' := by
  obtain ⟨s,u,xu,yu⟩ := e
  obtain ⟨p,v,yv,zv⟩ := d
  obtain rfl := h.app_unique f yu yv
  exact ⟨same_join s p,u,xu,zv⟩

def CAnchor (M : Ops V) (F J C m H : V) :=
  (∀ x y i, M.E x C → M.E y C → CLink M F m x y → M.App H x i → M.App H y i) ∧
  ∀ x y i u v, M.App H x i → M.App H y i → M.App F x u → M.App F y v →
    M.Same m x y ∧ ∃ A, M.App J u A ∧ M.App J v A

theorem cc_anchor (f : h.TapeLusin W F) (g : h.TapeLusin W' G)
    (cf : M.Sub C W) (cg : M.Sub C W') (hm : M.E m' M.N)
    (eq : Equates (M:=M) F G C m')
    (r : h.CRecords F W R l' t B J) (s : h.CRecords G W' R' l' t B' J') :
    ∃ N H, h.DFin N ∧ M.IsFun H C N ∧ CAnchor M F J C m' H ∧ CAnchor M G J' C m' H := by
  let N := h.prod (h.space m' M.two) (h.prod B B')
  let P := fun x i => ∃ p A D u v, i = M.op p (M.op A D) ∧ M.Same m' x p ∧
    M.App F x u ∧ M.App G x v ∧ M.App J u A ∧ M.App J' v D
  have det (x y i) (p : P x i) (d : P y i) :
      M.Same m' x y ∧ (∃ A u w, M.App F x u ∧ M.App F y w ∧ M.App J u A ∧ M.App J w A) ∧
        (∃ D v t, M.App G x v ∧ M.App G y t ∧ M.App J' v D ∧ M.App J' t D) := by
    obtain ⟨p,A,D,u,v,rfl,xp,xu,xv,ua,vd⟩ := p
    obtain ⟨q,A',D',w,t,e,yq,yw,yt,wa,td⟩ := d
    obtain ⟨rfl,j⟩ := h.op_inj.mp e
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp j
    exact ⟨same_join xp (same_flip yq),⟨A,u,w,xu,yw,ua,wa⟩,D,v,t,xv,yt,vd,td⟩
  obtain ⟨H,fh,e⟩ := h.function C N P (by unfold P Same;zf_form) (by
    intro x xc
    obtain ⟨p,hp,xp⟩ := h.cc_word hm (f.sub _ (cf _ xc))
    obtain ⟨u,hu,xu,_⟩ := f.ff.2 _ (cf _ xc)
    obtain ⟨v,hv,xv,_⟩ := g.ff.2 _ (cg _ xc)
    obtain ⟨A,ha,ua,_⟩ := r.2.1.2 _ hu
    obtain ⟨D,hd,vd,_⟩ := s.2.1.2 _ hv
    refine ⟨_,h.op_mem.mpr ⟨hp,h.op_mem.mpr ⟨ha,hd⟩⟩,⟨p,A,D,u,v,rfl,xp,xu,xv,ua,vd⟩,?_⟩
    rintro i hi ⟨q,A',D',u',v',rfl,xq,xu',xv',ua',vd'⟩
    obtain rfl := h.app_unique f.ff xu xu'
    obtain rfl := h.app_unique g.ff xv xv'
    obtain rfl := h.app_unique r.2.1 ua ua'
    obtain rfl := h.app_unique s.2.1 vd vd'
    have qp : q = p := h.fun_ext (h.space_iff.mp (h.op_mem.mp hi).1)
      (h.space_iff.mp hp) (fun i a w v => (xp i a w).mp ((xq i a w).mpr v))
    rw [qp])
  have stable (x y i) (xc : M.E x C) (yc : M.E y C)
      (l : CLink M F m' x y ∨ CLink M G m' x y) (xi : M.App H x i) : M.App H y i := by
    obtain ⟨_,hi,p,A,D,u,v,ip,xp,xu,xv,ua,vd⟩ := (e _ _).mp xi
    obtain ⟨w,_,yw,_⟩ := f.ff.2 _ (cf _ yc)
    obtain ⟨t,_,yt,_⟩ := g.ff.2 _ (cg _ yc)
    have same := l.elim And.left And.left
    have bij := eq x y u v w t xc yc same xu xv yw yt
    have uw : u = w := by
      rcases l with ⟨_,_,a,b⟩|⟨_,_,a,b⟩
      · exact (h.app_unique f.ff xu a).trans (h.app_unique f.ff b yw)
      exact bij.mpr ((h.app_unique g.ff xv a).trans (h.app_unique g.ff b yt))
    have vt := bij.mp uw
    exact (e _ _).mpr ⟨yc,hi,p,A,D,w,t,ip,same_join (same_flip same) xp,yw,yt,uw ▸ ua,vt ▸ vd⟩
  refine ⟨N,H,h.df_prod (h.df_space (h.df_nat hm)) (h.df_prod r.1 s.1),fh,
    ⟨fun _ _ _ a b l => stable _ _ _ a b (.inl l),?_⟩,
    ⟨fun _ _ _ a b l => stable _ _ _ a b (.inr l),?_⟩⟩
  · intro x y i u v xi yi xu yv
    obtain ⟨sm,⟨A,_,_,xw,yt,wa,ta⟩,_⟩ := det _ _ _ ((e _ _).mp xi).2.2 ((e _ _).mp yi).2.2
    exact ⟨sm,A,h.app_unique f.ff xw xu ▸ wa,h.app_unique f.ff yt yv ▸ ta⟩
  intro x y i u v xi yi xu yv
  obtain ⟨sm,_,A,_,_,xw,yt,wa,ta⟩ := det _ _ _ ((e _ _).mp xi).2.2 ((e _ _).mp yi).2.2
  exact ⟨sm,A,h.app_unique g.ff xw xu ▸ wa,h.app_unique g.ff yt yv ▸ ta⟩

end
end IU872.ZF.Ops.Model
