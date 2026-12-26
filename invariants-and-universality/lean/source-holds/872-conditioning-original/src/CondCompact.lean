import CondCells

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

def CLocal (M : Ops V) (K A : V) :=
  ∃ l, M.E l M.N ∧ ∀ x y, M.E x K → M.E y K → M.Same l x y → (M.E x A ↔ M.E y A)

theorem cc_local (r : h.CRead O A n U) (ck : h.ClosedIn K)
    (out : ∀ x, M.E x K → ¬ M.E x O) : CLocal M K A := by
  refine ⟨_,n.property,?_⟩
  intro x y xk yk s
  have tx := ck.1 _ xk
  have ty := ck.1 _ yk
  obtain ⟨p,fp,px⟩ := h.dyadic_restrict (h.nat_props n.property).1 (h.space_iff.mp tx)
  have py : M.Sub p y := by
    intro z hz
    obtain ⟨i,v,hi,_,rfl⟩ := fp.1 _ hz
    exact (s _ hi _).mp (px _ hz)
  exact (r.2 _ _ fp tx px (out _ xk)).symm.trans (r.2 _ _ fp ty py (out _ yk))

theorem cc_resolve (ck : h.ClosedIn K) (kw : M.Sub K W) (f : h.ReadsOn K F)
    (ff : M.IsFun F W h.tape) (hm : M.E m' M.N) (a : CMeas M F W m' A) (loc : CLocal M K A)
    (hx : M.E x' K) (ax : M.E x' A) :
    ∃ i, M.E i M.N ∧ ∀ y, M.E y K → CObs M F m' i x' y → M.E y A := by
  let bad := fun i y => M.E y K ∧ CObs M F m' i x' y ∧ ¬ M.E y A
  obtain ⟨D,_,e⟩ := h.graph M.N K bad (by unfold bad CObs Same;zf_form)
  apply Classical.byContradiction
  intro no
  obtain ⟨y,ty,late⟩ := h.dyadic_compact_tape D (fun _ _ v => ck.1 _ ((e _ _).mp v).2.1) (by
    intro i hi
    apply Classical.byContradiction
    intro miss
    exact no ⟨i,hi,fun y yk c => Classical.byContradiction fun ny =>
      miss ⟨y,(e _ _).mpr ⟨hi,yk,yk,c,ny⟩⟩⟩)
  have yk : M.E y K := by
    apply Classical.byContradiction
    intro ny
    obtain ⟨i,hi,d⟩ := ck.2 _ ty ny
    obtain ⟨_,_,_,_,v,s⟩ := late _ hi _ hi
    exact d _ (ck.1 _ ((e _ _).mp v).2.1) s ((e _ _).mp v).2.1
  obtain ⟨l,hl,r⟩ := loc
  obtain ⟨_,_,_,_,dy,sy⟩ := late _ hl _ hl
  obtain ⟨_,yk',_,_,ny⟩ := (e _ _).mp dy
  apply ny
  apply (r _ _ yk yk' sy).mp
  obtain ⟨u,hu,xu⟩ := f.2.1 _ hx
  obtain ⟨v,hv,yv⟩ := f.2.1 _ yk
  have xy : M.Same m' x' y := by
    obtain ⟨_,_,_,_,d,t⟩ := late _ hm _ hm
    exact same_join ((e _ _).mp d).2.2.2.1.1 (same_flip t)
  have eq : u = v := by
    apply h.fun_ext (h.space_iff.mp hu) (h.space_iff.mp hv)
    intro i hi w iw
    have si := h.ind.2 _ hi
    obtain ⟨p,hp,cmp⟩ := h.reads_uniform ck f si
    obtain ⟨j,z,_,le,d,t⟩ := late _ hp _ si
    obtain ⟨_,zk,_,⟨_,u',v',xu',zv',uv⟩,_⟩ := (e _ _).mp d
    obtain rfl := h.app_unique ff xu xu'
    exact (cmp _ _ _ _ yk zk yv zv' t _ h.ord_next w).mpr
      ((uv _ (le _ h.ord_next) w).mp iw)
  exact a.2 _ _ _ ax (kw _ yk) xy xu (eq.symm ▸ yv)


def CBall (M : Ops V) (K L n x : V) :=
  ∃ C, M.E C L ∧ ∀ y, M.E y K → M.Same n x y → M.E y C

theorem cc_ball (ck : h.ClosedIn K) (kw : M.Sub K W) (f : h.ReadsOn K F)
    (ff : M.IsFun F W h.tape) (hm : M.E m' M.N) (a : CMeas M F W m' A) (loc : CLocal M K A)
    (pool : CPool M F W m' K A G H)
    (chosen : ∀ C x, M.E C H → M.E x C → ∃ D, M.E D L ∧ M.Sub C D)
    (hx : M.E x' K) (ax : M.E x' A) (often : CFreq M F W m' G x') :
    ∃ n, M.E n M.N ∧ CBall M K L n x' := by
  obtain ⟨i,hi,res⟩ := h.cc_resolve ck kw f ff hm a loc hx ax
  obtain ⟨j,C,hj,ij,c,cg⟩ := often _ hi
  have ch : M.E C H := by
    refine (pool _).mpr ⟨cg,?_,j,x',hj,c⟩
    intro y yc yk
    obtain ⟨s,u,v,xu,yv,e⟩ := ((c _).mp yc).2
    exact res _ yk ⟨s,u,v,xu,yv,same_cut e ij⟩
  obtain ⟨D,dl,cd⟩ := chosen C _ ch (h.cc_self ff (kw _ hx) c)
  obtain ⟨u,_,xu⟩ := f.2.1 _ hx
  obtain ⟨p,hp,w⟩ := f.2.2 _ _ _ hx xu hj
  obtain ⟨n,hn,mn,pn⟩ := h.take_max hm hp
  refine ⟨n,hn,D,dl,?_⟩
  intro y yk s
  obtain ⟨v,_,yv⟩ := f.2.1 _ yk
  exact cd _ ((c _).mpr ⟨kw _ yk,same_cut s mn,u,v,xu,yv,w _ _ yk yv (same_cut s pn)⟩)

theorem cc_uniform (ck : h.ClosedIn K) (loc : CLocal M K A)
    (cover : ∀ x, M.E x K → M.E x A → ∃ n, M.E n M.N ∧ CBall M K L n x) :
    ∃ n, M.E n M.N ∧ ∀ x, M.E x K → M.E x A → CBall M K L n x := by
  obtain ⟨D,_,e⟩ := h.graph M.N K (fun i x => M.E x A ∧ ¬ CBall M K L i x)
    (by unfold CBall Same;zf_form)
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
  obtain ⟨n,hn,C,c,w⟩ := cover x xk ((r _ _ xk yk sx).mpr ya)
  obtain ⟨j,z,_,nj,d,t⟩ := late _ hn _ hn
  exact ((e _ _).mp d).2.2.2 ⟨C,c,fun y yk sy => w y yk (same_join t (same_cut sy nj))⟩

end
end IU872.ZF.Ops.Model
