import CondAnchor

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

variable {N W' K' R' B' J' l' : V}

structure CPanel (F W L R C N H m l : V) (t : BN M) (P : V) : Prop where
  typed : ∀ i x, M.App P i x → M.E i N ∧ M.E x W
  unique : ∀ i j x, M.App P i x → M.App P j x → i = j
  agree : ∀ i x, M.E x C → (M.App P i x ↔ M.App H x i)
  root : ∀ i A, (∀ x, M.E x A ↔ M.App P i x) → CMeas M F W m A
  past : ∀ i x y, M.App P i x → M.App P i y → M.Same m x y
  cells : ∀ i n z D, M.E n l → M.Sub m n → CEvent M W L n D →
    ∃ A, (∀ x, M.E x A ↔ M.App P i x ∧ M.Same n z x) ∧ CMeas M F W n A ∧
      ((∃ x, M.E x A) → ∃ a b : BN M, b ⊞ a = t ∧
        (∀ x, M.E x A → M.App R (M.op (M.op n t.val) x) b.val) ∧
        ∀ X, M.Sub X A → CMeas M F W n X → h.CBracket D X a b)

theorem cc_panel (f : h.TapeLusin W F) (c : h.CForecast F W L R K)
    (cf : M.Sub C W) (hl : M.E l' M.N) (r : h.CRecords F W R l' t B J)
    (ff : M.IsFun H C N) (a : CAnchor M F J C m' H) :
    ∃ P, h.CPanel F W L R C N H m' l' t P := by
  obtain ⟨P,_,e⟩ := h.graph N W (fun i x => ∃ y, M.App H y i ∧ CLink M F m' x y)
    (by unfold CLink Same;zf_form)
  have cl (i x y u) (px : M.App P i x) (yw : M.E y W) (sm : M.Same m' x y)
      (xu : M.App F x u) (yu : M.App F y u) : M.App P i y := by
    obtain ⟨hi,_,z,zi,xz⟩ := (e _ _).mp px
    exact (e _ _).mpr ⟨hi,yw,z,zi,h.cc_link_join f.ff ⟨same_flip sm,u,yu,xu⟩ xz⟩
  have same (i x y) (px : M.App P i x) (py : M.App P i y) :
      M.Same m' x y ∧ ∃ u v A, M.App F x u ∧ M.App F y v ∧ M.App J u A ∧ M.App J v A := by
    obtain ⟨_,_,z,zi,s,u,xu,zu⟩ := (e _ _).mp px
    obtain ⟨_,_,w,wi,d,v,yv,wv⟩ := (e _ _).mp py
    obtain ⟨p,A,ua,va⟩ := a.2 _ _ _ _ _ zi wi zu wv
    exact ⟨same_join s (same_join p (same_flip d)),u,v,A,xu,yv,ua,va⟩
  refine ⟨P,(fun _ _ v => ⟨((e _ _).mp v).1,((e _ _).mp v).2.1⟩),
    ?_,?_,?_,(fun _ _ _ x y => (same _ _ _ x y).1),?_⟩
  · intro i j x px qx
    obtain ⟨_,_,y,yi,xy⟩ := (e _ _).mp px
    obtain ⟨_,_,z,zj,xz⟩ := (e _ _).mp qx
    have yz := h.cc_link_join f.ff (cc_link_flip xy) xz
    exact h.app_unique ff (a.1 _ _ _ (h.app_mem ff yi).1 (h.app_mem ff zj).1 yz yi) zj
  · intro i x xc
    constructor
    · intro px
      obtain ⟨_,_,y,yi,xy⟩ := (e _ _).mp px
      exact a.1 _ _ _ (h.app_mem ff yi).1 xc (cc_link_flip xy) yi
    intro xi
    obtain ⟨u,_,xu,_⟩ := f.ff.2 _ (cf _ xc)
    exact (e _ _).mpr ⟨(h.app_mem ff xi).2,cf _ xc,x,xi,(fun _ _ _ => Iff.rfl),u,xu,xu⟩
  · intro i A p
    exact ⟨(fun _ v => ((e _ _).mp ((p _).mp v)).2.1),fun _ _ _ x y s u v =>
      (p _).mpr (cl _ _ _ _ ((p _).mp x) y s u v)⟩
  intro i n z D hn mn d
  have ht := (h.nat_props hl).1 _ hn
  obtain ⟨A,p⟩ := h.sep W (fun x => M.App P i x ∧ M.Same n z x) (by unfold Same;zf_form)
  have eq (x) : M.E x A ↔ M.App P i x ∧ M.Same n z x :=
    (p _).trans ⟨And.right,fun v => ⟨((e _ _).mp v.1).2.1,v⟩⟩
  refine ⟨A,eq,⟨fun _ u => ((p _).mp u).1,?_⟩,?_⟩
  · intro x y u ax yw s xu yu
    obtain ⟨px,zx⟩ := (eq _).mp ax
    exact (eq _).mpr ⟨cl _ _ _ _ px yw (same_cut s mn) xu yu,same_join zx s⟩
  rintro ⟨x,xa⟩
  obtain ⟨px,zx⟩ := (eq _).mp xa
  obtain ⟨u,v,w,score⟩ := c.grid n ht t x ((p _).mp xa).1
  have atA (y) (ya : M.E y A) : M.App R (M.op (M.op n t.val) y) v.val := by
    obtain ⟨py,zy⟩ := (eq _).mp ya
    obtain ⟨_,_,_,_,xu,yv,jx,jy⟩ := same _ _ _ px py
    exact h.cc_record_eq f c hl r xu yv jx jy hn (same_join (same_flip zx) zy) score
  exact ⟨u,v,w,atA,fun X sub meas =>
    c.calibrated _ _ ht d t u v w X meas (fun _ b => atA _ (sub _ b))⟩


def CPanels (F G W W' L R R' C m l : V) (t : BN M) :=
  ∃ N H P Q, h.DFin N ∧ M.IsFun H C N ∧ h.CPanel F W L R C N H m l t P ∧
    h.CPanel G W' L R' C N H m l t Q ∧
    ∀ x, M.E x C → ∃ i, M.E i N ∧ M.App P i x ∧ M.App Q i x ∧
      ∀ j, (M.App P j x ↔ j = i) ∧ (M.App Q j x ↔ j = i)

theorem cc_panels (f : h.TapeLusin W F) (g : h.TapeLusin W' G)
    (c : h.CForecast F W L R K) (d : h.CForecast G W' L R' K')
    (cf : M.Sub C W) (cg : M.Sub C W') (hm : M.E m' M.N) (eq : Equates (M:=M) F G C m')
    (hl : M.E l' M.N) (t : BN M) : h.CPanels F G W W' L R R' C m' l' t := by
  obtain ⟨B,J,r⟩ := h.cc_records F W R hl t
  obtain ⟨B',J',s⟩ := h.cc_records G W' R' hl t
  obtain ⟨N,H,df,fh,u,v⟩ := h.cc_anchor f g cf cg hm eq r s
  obtain ⟨P,p⟩ := h.cc_panel f c cf hl r fh u
  obtain ⟨Q,q⟩ := h.cc_panel g d cg hl s fh v
  refine ⟨N,H,P,Q,df,fh,p,q,?_⟩
  intro x xc
  obtain ⟨i,hi,xi,_⟩ := fh.2 _ xc
  have px := (p.agree _ _ xc).mpr xi
  have qx := (q.agree _ _ xc).mpr xi
  exact ⟨i,hi,px,qx,fun _ => ⟨⟨fun e => p.unique _ _ _ e px,fun e => e.symm ▸ px⟩,
    ⟨fun e => q.unique _ _ _ e qx,fun e => e.symm ▸ qx⟩⟩⟩


end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
open Ops.Model

theorem paired_conditioning {V : Type u} {E : V → V → Prop} (z : ZFAD E) {F G W Y : V}
    (f : z.model.TapeLusin W F) (g : z.model.TapeLusin Y G)
    (eq : ∀ x u v, z.ops.App F x u → z.ops.App G x v → z.model.SameDegree u v) (L : V) :
    ∃ R K S J, z.model.CForecast F W L R K ∧ z.model.CForecast G Y L S J ∧
      ∀ k, E k z.ops.N → ∃ O C m, z.model.PrefixCap k z.model.tape O ∧
        (∀ x, E x C ↔ E x z.model.tape ∧ ¬ E x O) ∧ E m z.ops.N ∧
        ∀ l, E l z.ops.N → ∀ t : BN z.ops, z.model.CPanels F G W Y L R S C m l t := by
  obtain ⟨R,K,c⟩ := z.conditional_grid f L
  obtain ⟨S,J,d⟩ := z.conditional_grid g L
  obtain ⟨P,p⟩ := z.model.program_list
  obtain ⟨D,I,i,all⟩ := z.compare_observations p f g eq
  refine ⟨R,K,S,J,c,d,?_⟩
  intro k hk
  obtain ⟨O,C,m,cap,w,cmp⟩ := all _ hk
  exact ⟨O,C,m,cap,w,cmp.width,fun _ hl t => z.model.cc_panels f g c d
    (fun _ a => ((i _).mp (cmp.sub _ a)).1) (fun _ a => ((i _).mp (cmp.sub _ a)).2)
      cmp.width cmp.equal hl t⟩

end IU872.ZF.ZFAD
