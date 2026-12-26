import CondCompact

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

structure CClass (W G : V) : Prop where
  sub : ∀ U, M.E U G → M.Sub U W
  empty : M.E M.zero G
  add : ∀ X U C, VPart M X U C → M.E U G → M.E C G → M.E X G
  lim : ∀ A, M.Sub A W → (∀ k : BN M, ∃ O U, h.PrefixCap k.val h.tape O ∧ M.E U G ∧
    ∀ x, M.E x h.tape → ¬ M.E x O → (M.E x A ↔ M.E x U)) → M.E A G

theorem cc_finite_cover (cl : h.CClass W G) (ck : h.ClosedIn K)
    (good : ∀ C, M.E C L → M.E C G ∧ ∀ x, M.E x C → M.E x K → M.E x A)
    (disj : ∀ C D x, M.E C L → M.E D L → M.E x C → M.E x D → C = D)
    (hn : M.E n' M.N) (cover : ∀ x, M.E x K → M.E x A → CBall M K L n' x) :
    ∃ U, M.E U G ∧ ∀ x, M.E x K → (M.E x A ↔ M.E x U) := by
  let P := fun B => ∃ U, M.E U G ∧
    (∀ x, M.E x U → ∃ C, M.E C L ∧ M.E x C ∧ M.Sub C U) ∧
    (∀ x p, M.E x K → M.E x A → M.E p B → M.IsFun p n' M.two → M.Sub p x → M.E x U)
  suffices s : P (h.space n' M.two) by
    obtain ⟨U,g,un,c⟩ := s
    refine ⟨U,g,?_⟩
    intro x xk
    constructor
    · intro ax
      obtain ⟨p,fp,px⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp (ck.1 _ xk))
      exact c _ _ xk ax (h.space_iff.mpr fp) fp px
    intro xu
    obtain ⟨C,l,xc,_⟩ := un _ xu
    exact (good _ l).2 _ xc xk
  refine h.df_ind (h.df_space (h.df_nat hn)) P (by unfold P Sub IsFun;zf_form)
    ⟨M.zero,cl.empty,fun _ e => (h.empty e).elim,fun _ _ _ _ e => (h.empty e).elim⟩ ?_
  rintro B p D ⟨U,g,un,c⟩ _ e
  by_cases done : ∀ x, M.E x K → M.E x A → M.IsFun p n' M.two → M.Sub p x → M.E x U
  · refine ⟨U,g,un,?_⟩
    intro x q xk ax qd fq qx
    rcases (e _).mp qd with qb|rfl
    · exact c _ _ xk ax qb fq qx
    exact done _ xk ax fq qx
  have miss : ∃ x, M.E x K ∧ M.E x A ∧ M.IsFun p n' M.two ∧ M.Sub p x ∧ ¬ M.E x U := by
    apply Classical.byContradiction
    intro no
    exact done fun x xk ax fp px => Classical.byContradiction fun v => no ⟨x,xk,ax,fp,px,v⟩
  obtain ⟨x,xk,ax,fp,px,nx⟩ := miss
  obtain ⟨C,l,w⟩ := cover x xk ax
  have xc := w _ xk (fun _ _ _ => Iff.rfl)
  have cg := (good _ l).1
  obtain ⟨X,d⟩ := h.sep W (fun y => M.E y U ∨ M.E y C) (by zf_form)
  have part : VPart M X U C := by
    refine ⟨fun _ => (d _).trans ⟨And.right,fun v =>
      ⟨v.elim (cl.sub _ g _) (cl.sub _ cg _),v⟩⟩,?_⟩
    intro y yu yc
    obtain ⟨R,r,yr,ru⟩ := un _ yu
    obtain rfl := disj _ _ _ l r yc yr
    exact nx (ru _ xc)
  have ux : M.Sub U X := fun _ u => (part.1 _).mpr (.inl u)
  have cx : M.Sub C X := fun _ v => (part.1 _).mpr (.inr v)
  refine ⟨X,cl.add _ _ _ part g cg,?_,?_⟩
  · intro y yx
    rcases (part.1 _).mp yx with yu|yc
    · obtain ⟨R,r,yr,ru⟩ := un _ yu
      exact ⟨_,r,yr,fun _ v => ux _ (ru _ v)⟩
    exact ⟨_,l,yc,cx⟩
  intro y q yk ay qd fq qy
  rcases (e _).mp qd with qb|rfl
  · exact ux _ (c _ _ yk ay qb fq qy)
  exact cx _ (w _ yk (h.v_word fq (ck.1 _ xk) (ck.1 _ yk) px qy))

theorem cc_full (ready : h.CReady) (cl : h.CClass W G) (f : h.TapeLusin W F)
    (hm : M.E m' M.N) (a : CMeas M F W m' A)
    (often : ∀ x, M.E x A → CFreq M F W m' G x) : M.E A G := by
  apply cl.lim A a.1
  intro k
  obtain ⟨P,n,U,cp,ra⟩ := ready A (fun _ x => f.sub _ (a.1 _ x)) (S k)
  obtain ⟨Q,cq,w,l⟩ := f.pieces _ (S k).property
  obtain ⟨O,co,po,qo⟩ := h.cap_pair k.property cp cq
  obtain ⟨K,ck,e⟩ := h.closed_out (h.cap_open co)
  have nq : ∀ x, M.E x K → ¬ M.E x Q := fun _ x z => ((e _).mp x).2 (qo _ z)
  have kw : M.Sub K W := fun x t => w x (ck.1 _ t) (nq _ t)
  have read : h.ReadsOn K F := by
    refine ⟨ck.1,?_,?_⟩
    · intro x xk
      obtain ⟨u,hu,xu,_⟩ := f.ff.2 _ (kw _ xk)
      exact ⟨u,hu,xu⟩
    intro x u i xk xu hi
    obtain ⟨j,hj,r⟩ := l _ _ _ xu (nq _ xk) hi
    exact ⟨j,hj,fun y v yk yv s => r y v yv (nq _ yk) s⟩
  have loc := h.cc_local (h.cc_expand ra po) ck (fun _ x => ((e _).mp x).2)
  obtain ⟨H,pool⟩ := h.cc_pool F W m' K A G
  obtain ⟨L,lh,disj,chosen⟩ := h.cc_first f.ff pool
  obtain ⟨i,hi,cover⟩ := h.cc_uniform ck loc
    (fun x xk xa => h.cc_ball ck kw read f.ff hm a loc pool chosen xk xa (often x xa))
  have good (C) (l : M.E C L) := (pool _).mp (lh _ l)
  obtain ⟨X,g,r⟩ := h.cc_finite_cover cl ck (fun C l => ⟨(good C l).1,(good C l).2.1⟩)
    disj hi cover
  exact ⟨O,X,co,g,fun x tx no => r x ((e x).mpr ⟨tx,no⟩)⟩

end
end IU872.ZF.Ops.Model
