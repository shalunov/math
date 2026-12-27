import UseTree

/-! Pointwise operations on partial numerical graphs. The tags separate
the archived constructors. The existence proofs type-check every pair
before inserting it into the defining internal graph. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000

variable {t g a f f' n i v : V}

def ULabel (M : Ops V) (t : V) (p q r s : Prop) :=
  (t = M.zero ∧ p) ∨ (t = M.succ M.zero ∧ q) ∨
  (t = M.two ∧ r) ∨ (t = M.succ M.two ∧ s)

include h in
theorem use_labels {p q r s p' q' r' s' : Prop}
    (u : ULabel M t p q r s) (w : ULabel M t p' q' r' s') :
    (p ∧ p') ∨ (q ∧ q') ∨ (r ∧ r') ∨ (s ∧ s') := by
  have nz {i} : M.zero ≠ M.succ i := Ne.symm h.succ_ne_zero
  have eq {i j} : M.succ i = M.succ j ↔ i = j := ⟨h.succ_cancel,congrArg M.succ⟩
  rcases u with ⟨rfl,b⟩|⟨rfl,b⟩|⟨rfl,b⟩|⟨rfl,b⟩ <;>
    simp only [ULabel,two,eq,nz,h.succ_ne_zero,false_and,true_and,false_or,or_false] at w
  · exact .inl ⟨b,w⟩
  · exact .inr (.inl ⟨b,w⟩)
  · exact .inr (.inr (.inl ⟨b,w⟩))
  · exact .inr (.inr (.inr ⟨b,w⟩))

include h in
theorem use_label {p q r s : Prop} (u : p ∨ q ∨ r ∨ s) :
    ∃ t, M.E t M.N ∧ ULabel M t p q r s := by
  rcases u with b|b|b|b
  · exact ⟨_,h.ind.1,.inl ⟨rfl,b⟩⟩
  · exact ⟨_,h.ind.2 _ h.ind.1,.inr (.inl ⟨rfl,b⟩)⟩
  · exact ⟨_,h.ind.2 _ (h.ind.2 _ h.ind.1),.inr (.inr (.inl ⟨rfl,b⟩))⟩
  · exact ⟨_,h.ind.2 _ (h.ind.2 _ (h.ind.2 _ h.ind.1)),.inr (.inr (.inr ⟨rfl,b⟩))⟩

def UAct (t g a f : V) := ULabel M t
  (∀ i v, M.App f i v ↔ ∃ j k, M.App g i j ∧ M.App a i k ∧ M.Enc h.pairTable j k v)
  (∀ i v, M.App f i v ↔ ∃ j, M.App a i j ∧ M.App g j v)
  (∀ i v, M.App f i v ↔ ∃ b n, M.Enc h.pairTable b n i ∧ M.PrimTrace h.pairTable g a b n v)
  (M.SearchRule h.pairTable g f)

include h in
theorem use_ext (p : M.Partial f) (q : M.Partial f')
    (e : ∀ i j, M.E i M.N → (M.App f i j ↔ M.App f' i j)) : f = f' := by
  apply h.ext
  intro z
  constructor
  · intro hz
    obtain ⟨i,j,hi,_,rfl⟩ := p.1 _ hz
    exact (e i j hi).mp hz
  · intro hz
    obtain ⟨i,j,hi,_,rfl⟩ := q.1 _ hz
    exact (e i j hi).mpr hz

theorem use_act_eq (p : M.Partial f) (q : M.Partial f')
    (u : h.UAct t g a f) (w : h.UAct t g a f') : f = f' := by
  apply h.use_ext p q
  intro i j _
  rcases h.use_labels u w with ⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩ <;>
    exact (b i j).trans (c i j).symm

include h in
theorem use_mem (pf : M.Partial f) (a : M.App f i v) : M.E i M.N ∧ M.E v M.N :=
  h.op_mem.mp (h.prod_iff.mpr (pf.1 _ a))

include h in
private theorem graph_partial (p : V → V → Prop) (fo : M.FO (fun x : V × V => p x.1 x.2))
    (ty : ∀ i v, p i v → M.E i M.N ∧ M.E v M.N)
    (det : ∀ i v w, p i v → p i w → v = w) :
    ∃ f, M.Partial f ∧ ∀ i v, M.App f i v ↔ p i v := by
  obtain ⟨f,sub,ef⟩ := h.graph M.N M.N p fo
  have iff (i v) : M.App f i v ↔ p i v :=
    (ef i v).trans ⟨fun e => e.2.2,fun e => ⟨(ty _ _ e).1,(ty _ _ e).2,e⟩⟩
  exact ⟨f,⟨fun _ e => h.prod_iff.mp (sub _ e),fun _ _ _ b c =>
    det _ _ _ ((iff _ _).mp b) ((iff _ _).mp c)⟩,iff⟩

/-- Uniqueness for primitive traces allowing undefined steps. -/
private theorem ptrace_eq {b w : V} (pg : M.Partial g) (pa : M.Partial a)
    (hn : M.E n M.N) (x : M.PrimTrace h.pairTable g a b n v)
    (y : M.PrimTrace h.pairTable g a b n w) : v = w := by
  obtain ⟨r,fr,rv,⟨i,gi,ri⟩,sr⟩ := x
  obtain ⟨s,fs,sw,⟨j,gj,sj⟩,ss⟩ := y
  let P := fun k => M.E k (M.succ n) → ∀ u d, M.App r k u → M.App s k d → u = d
  refine h.nat_ind P (by unfold P; zf_form) ?_ ?_ hn h.ord_next _ _ rv sw
  · intro _ u d ru sd
    exact (h.app_unique fr ru ri).trans ((pg.2 _ _ _ gi gj).trans (h.app_unique fs sj sd))
  · intro k _ ih hk u d ru sd
    have kn := h.ord_prev hn hk
    obtain ⟨u',j,p,z,rk,ej,ep,az,rz⟩ := sr _ kn
    obtain ⟨d',l,q,w,sk,el,eq,aw,sw⟩ := ss _ kn
    obtain rfl := ih (h.succ.mpr (.inl kn)) _ _ rk sk
    obtain rfl := h.enc_val ej el
    obtain rfl := h.enc_val ep eq
    exact (h.app_unique fr ru rz).trans ((pa.2 _ _ _ az aw).trans (h.app_unique fs sw sd))

theorem use_act_exists {b c d : V} (legal : h.UAct t b c d)
    (pg : M.Partial g) (pa : M.Partial a) : ∃ f, M.Partial f ∧ h.UAct t g a f := by
  rcases legal with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · let p := fun i v => ∃ j k, M.App g i j ∧ M.App a i k ∧ M.Enc h.pairTable j k v
    have ty (i v) (e : p i v) : M.E i M.N ∧ M.E v M.N := by
      obtain ⟨_,_,x,_,r⟩ := e
      exact ⟨(h.use_mem pg x).1,((h.pairTable_spec _ _ _).mp r).2.2.1⟩
    have det (i v w) (e : p i v) (e' : p i w) : v = w := by
      obtain ⟨_,_,x,y,r⟩ := e
      obtain ⟨_,_,x',y',r'⟩ := e'
      obtain rfl := pg.2 _ _ _ x x'
      obtain rfl := pa.2 _ _ _ y y'
      exact h.enc_val r r'
    obtain ⟨f,pf,ef⟩ := h.graph_partial p (by unfold p Enc; zf_form) ty det
    exact ⟨f,pf,.inl ⟨rfl,ef⟩⟩
  · let p := fun i v => ∃ j, M.App a i j ∧ M.App g j v
    have ty (i v) (e : p i v) : M.E i M.N ∧ M.E v M.N := by
      obtain ⟨_,x,y⟩ := e
      exact ⟨(h.use_mem pa x).1,(h.use_mem pg y).2⟩
    have det (i v w) (e : p i v) (e' : p i w) : v = w := by
      obtain ⟨_,x,y⟩ := e
      obtain ⟨_,x',y'⟩ := e'
      obtain rfl := pa.2 _ _ _ x x'
      exact pg.2 _ _ _ y y'
    obtain ⟨f,pf,ef⟩ := h.graph_partial p (by unfold p; zf_form) ty det
    exact ⟨f,pf,.inr (.inl ⟨rfl,ef⟩)⟩
  · let p := fun i v => ∃ b n, M.Enc h.pairTable b n i ∧ M.PrimTrace h.pairTable g a b n v
    have ty (i v) (e : p i v) : M.E i M.N ∧ M.E v M.N := by
      obtain ⟨_,_,r,_,fr,rv,_⟩ := e
      exact ⟨((h.pairTable_spec _ _ _).mp r).2.2.1,(h.app_mem fr rv).2⟩
    have det (i v w) (e : p i v) (e' : p i w) : v = w := by
      obtain ⟨_,_,r,x⟩ := e
      obtain ⟨_,_,r',x'⟩ := e'
      obtain ⟨rfl,rfl⟩ := h.enc_inj r r'
      exact h.ptrace_eq pg pa ((h.pairTable_spec _ _ _).mp r).2.1 x x'
    obtain ⟨f,pf,ef⟩ := h.graph_partial p (by unfold p PrimTrace Enc; zf_form) ty det
    exact ⟨f,pf,.inr (.inr (.inl ⟨rfl,ef⟩))⟩
  · let p := fun i n => (∃ k, M.Enc h.pairTable i n k ∧ M.App g k M.zero) ∧
      ∀ j, M.E j n → ∃ k w, M.Enc h.pairTable i j k ∧ M.App g k w ∧ ¬ w = M.zero
    have ty (i v) (e : p i v) : M.E i M.N ∧ M.E v M.N := by
      obtain ⟨_,r,_⟩ := e.1
      obtain ⟨hi,hv,_⟩ := (h.pairTable_spec _ _ _).mp r
      exact ⟨hi,hv⟩
    have no {i v w} (e : p i v) (e' : p i w) (vw : M.E v w) : False := by
      obtain ⟨_,r,x⟩ := e.1
      obtain ⟨_,_,r',x',bad⟩ := e'.2 _ vw
      obtain rfl := h.enc_val r r'
      exact bad (pg.2 _ _ _ x' x)
    have det (i v w) (e : p i v) (e' : p i w) : v = w := by
      rcases h.compare_nat (ty _ _ e).2 (ty _ _ e').2 with a|a
      · exact (no e e' a).elim
      · exact ((h.succ.mp a).resolve_left (no e' e)).symm
    obtain ⟨f,pf,ef⟩ := h.graph_partial p (by unfold p Enc; zf_form) ty det
    exact ⟨f,pf,.inr (.inr (.inr ⟨rfl,ef⟩))⟩

end IU872.ZF.Ops.Model
