import CondSpill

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

def CMark (M : Ops V) (T m t x j : V) :=
  j = t ∨ ∃ i, M.E i M.N ∧ M.AddTrace j i t ∧ M.App T (M.op m (M.op i j)) x

def CScore (W T R : V) :=
  M.IsFun R (h.prod (h.prod M.N M.N) W) M.N ∧
    ∀ m t x j, M.App R (M.op (M.op m t) x) j →
      CMark M T m t x j ∧ ∀ k, M.E k j → ¬ CMark M T m t x k

theorem cc_score (W T : V) : ∃ R, h.CScore W T R := by
  let p := fun z j => ∃ m t x, z = M.op (M.op m t) x ∧ CMark M T m t x j
  obtain ⟨R,f,e⟩ := h.least_map (h.prod (h.prod M.N M.N) W) p (by unfold p CMark AddTrace;zf_form) (by
    intro z hz
    obtain ⟨w,x,hw,_,rfl⟩ := h.prod_iff.mp hz
    obtain ⟨m,t,_,ht,rfl⟩ := h.prod_iff.mp hw
    exact ⟨t,ht,m,t,x,rfl,.inl rfl⟩)
  refine ⟨R,f,?_⟩
  intro m t x j app
  obtain ⟨⟨_,_,_,eq,mk⟩,l⟩ := e _ _ app
  obtain ⟨eq',rfl⟩ := h.op_inj.mp eq
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq'
  exact ⟨mk,fun k hk u => l k hk ⟨_,_,_,rfl,u⟩⟩

theorem cc_grid (s : h.CScore W T R) (hm : M.E m' M.N)
    (t : BN M) (hx : M.E x' W) :
    ∃ a b : BN M, b ⊞ a = t ∧ M.App R (M.op (M.op m' t.val) x') b.val := by
  obtain ⟨j,hj,app,_⟩ := s.1.2 _ (h.op_mem.mpr ⟨h.op_mem.mpr ⟨hm,t.property⟩,hx⟩)
  let b : BN M := ⟨j,hj⟩
  rcases (s.2 _ _ _ _ app).1 with w|⟨i,hi,e,_⟩
  · exact ⟨Z,b,by rw [h.st_zero];exact Subtype.ext w,app⟩
  exact ⟨⟨i,hi⟩,b,Subtype.ext (h.st_val b ⟨i,hi⟩ e).symm,app⟩

theorem cc_high (s : h.CScore W T R) (eq : b ⊞ S a = t)
    (app : M.App R (M.op (M.op m' t.val) x') b.val) :
    M.App T (M.op m' (M.op (S a).val b.val)) x' := by
  rcases (s.2 _ _ _ _ app).1 with w|⟨i,hi,e,u⟩
  · have ne : b ≺ b ⊞ S a := by rw [h.st_succ];exact h.st_lts.mpr (h.st_grow _ _)
    have r : b = t := Subtype.ext w
    rw [eq] at ne
    exact (h.st_not ne (by rw [r];exact fun _ v => v)).elim
  have d : S a = (⟨i,hi⟩ : BN M) := h.st_cancel (eq.trans (Subtype.ext (h.st_val b ⟨i,hi⟩ e)))
  rw [d]
  exact u

theorem cc_low (s : h.CScore W T R) (eq : S b ⊞ a = t)
    (app : M.App R (M.op (M.op m' t.val) x') (S b).val) :
    ¬ M.App T (M.op m' (M.op (S a).val b.val)) x' := by
  intro u
  have d : b ⊞ S a = t := by rw [h.st_succ,← h.st_sadd];exact eq
  exact (s.2 _ _ _ _ app).2 _ h.ord_next
    (.inr ⟨_,(S a).property,by rw [← d];exact h.st_trace b (S a),u⟩)

theorem cc_mark_eq (_f : h.TapeLusin W F) (t' : h.CChart F W L T)
    (hm : M.E m' M.N) (_hx : M.E x' W) (hy : M.E y' W)
    (same : M.Same m' x' y') (xu : M.App F x' u') (yu : M.App F y' u')
    (t : BN M) (j : V) (hj : M.E j M.N) :
    CMark M T m' t.val x' j → CMark M T m' t.val y' j := by
  rintro (r|⟨i,hi,e,c⟩)
  · exact .inl r
  obtain ⟨D,d⟩ := h.cc_event W L m'
  obtain ⟨_,_,_,_,q,w⟩ := t' _ hm ⟨i,hi⟩ ⟨j,hj⟩ D d
  have xh := (w _).mp c
  exact .inr ⟨i,hi,e,(w _).mpr (q.1.2 _ _ _ xh hy same xu yu)⟩


theorem cc_score_eq (f : h.TapeLusin W F) (t' : h.CChart F W L T) (s : h.CScore W T R)
    (hm : M.E m' M.N) (hx : M.E x' W) (hy : M.E y' W)
    (same : M.Same m' x' y') (xu : M.App F x' u') (yu : M.App F y' u')
    (app : M.App R (M.op (M.op m' t.val) x') b.val) :
    M.App R (M.op (M.op m' t.val) y') b.val := by
  obtain ⟨_,v,_,y⟩ := h.cc_grid s hm t hy
  have r := s.2 _ _ _ _ app
  have q := s.2 _ _ _ _ y
  have le : b ≼ v := by
    rcases h.st_lt_or v b with l|l
    · exact (r.2 _ l (h.cc_mark_eq f t' hm hy hx (same_flip same) yu xu t _ v.property q.1)).elim
    exact l
  rcases h.st_lt_or b v with l|l
  · exact (q.2 _ l (h.cc_mark_eq f t' hm hx hy same xu yu t _ b.property r.1)).elim
  rw [h.st_antisymm le l]
  exact y

theorem cc_band (f : h.TapeLusin W F) (r : h.CChart F W L T) (s : h.CScore W T R)
    (hm : M.E m' M.N) (t b : BN M) :
    ∃ H, CMeas M F W m' H ∧
      ∀ x, M.E x H ↔ M.E x W ∧ M.App R (M.op (M.op m' t.val) x) b.val := by
  obtain ⟨H,e⟩ := h.sep W (fun x => M.App R (M.op (M.op m' t.val) x) b.val) (by zf_form)
  refine ⟨H,⟨(fun _ v => ((e _).mp v).1),?_⟩,e⟩
  intro x y u xh yw eq xu yu
  obtain ⟨xw,app⟩ := (e _).mp xh
  exact (e _).mpr ⟨yw,h.cc_score_eq f r s hm xw yw eq xu yu app⟩

def CBracket (D C : V) (a b : BN M) :=
  ∀ X Y, CPieces M D C X Y →
    (∀ i : BN M, a = S i → h.CLe (S i) X b Y) ∧
    (∀ j : BN M, b = S j → h.CLe j Y (S a) X)

theorem cc_calibrated_grid (r : h.CChart F W L T) (s : h.CScore W T R)
    (hm : M.E m' M.N) (d : CEvent M W L m' D) (eq : b ⊞ a = t)
    (c : CMeas M F W m' C)
    (score : ∀ x, M.E x C → M.App R (M.op (M.op m' t.val) x) b.val) :
    h.CBracket D C a b := by
  intro X Y p
  constructor
  · rintro i rfl
    obtain ⟨_,_,_,_,q,w⟩ := r _ hm (S i) b D d
    exact (q.2 _ _ _ c p).1 (fun x xc => (w _).mp (h.cc_high s eq (score _ xc)))
  rintro j rfl
  obtain ⟨_,_,_,_,q,w⟩ := r _ hm (S a) j D d
  exact (q.2 _ _ _ c p).2 (fun x xc xh => h.cc_low s eq (score _ xc) ((w _).mpr xh))

end
end IU872.ZF.Ops.Model
