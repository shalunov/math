import StageRec824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {X p C D n m T U : M.obj}
include h
theorem compare_tables (g : syntaxTree M C) (on' : M.Ordinal n) (om : M.Ordinal m)
    (v : table M X p C n T) (u : table M X p C m U) :
    ∀ i, M.mem i n → M.mem i m → ∀ c, M.atPair C i c → ∀ s, env M X s →
       (M.atPair T c s ↔ M.atPair U c s) := by
  let bad := fun i => M.mem i m ∧ ∃ c s, M.atPair C i c ∧ env M X s ∧
    ¬ (M.atPair T c s ↔ M.atPair U c s)
  let q := both (.mem 0 1) (someQ (someQ (both (cell 4 2 1)
    (both (F.envF 5 6 0) (neg (equiv (cell 7 1 0) (cell 8 1 0)))))))
  obtain ⟨S,f⟩ := h.separation q
    (push m (push C (push M.omega (push X (push T fun _ => U))))) n
  have b : ∀ i, M.mem i S ↔ M.mem i n ∧ bad i := by
    intro i
    rw [f]
    have t := fun c s => F.env_ok h (push s (push c (push i
      (push m (push C (push M.omega (push X (push T fun _ => U)))))))) 5 6 0 rfl
    simp only [q,bad,both_ok,mem_ok,some_ok,cell_ok _ h,t,neg_ok,equiv_ok,push]
  intro i ni mi c y s a
  apply Classical.byContradiction
  intro z
  obtain ⟨j,pj,minj⟩ := h.foundation S (h.ne_empty ((b i).mpr ⟨ni,mi,c,s,y,a,z⟩))
  obtain ⟨jn,jm,d,r,e,er,ne⟩ := (b _).mp pj
  obtain ⟨_,k,l,b',rfl,t⟩ := g _ _ e
  apply ne
  rw [v _ ⟨j,jn,e⟩ _ er,u _ ⟨j,jm,e⟩ _ er,node_test h,node_test h]
  refine locality h t er ?_
  rintro e' ⟨k,kj,y'⟩ t' u'
  exact Classical.byContradiction fun no => minj k kj
    ((b _).mpr ⟨on'.1 _ jn _ kj,om.1 _ jm _ kj,e',t',y',u',no⟩)

def recorded (M : Sets.{u}) (X p C c s : M.obj) :=
  ∃ n T, nat M n ∧ below M C n c ∧ table M X p C n T ∧ M.atPair T c s

theorem recorded_iff (g : syntaxTree M C) (nn : nat M n) (v : table M X p C n T)
    {c s : M.obj} (a : below M C n c) (r : env M X s) :
    recorded M X p C c s ↔ M.atPair T c s := by
  refine ⟨?_,fun z => ⟨_,_,nn,a,v,z⟩⟩
  rintro ⟨m,U,nm,d,b,z⟩
  have t := compare_tables h g (ZF.downward h.omega_ord nm) (ZF.downward h.omega_ord nn) b v
  rcases h.omega_ord.2.2 _ _ nm nn with rfl|e|e
  · obtain ⟨i,l,f⟩ := d
    exact (t _ l l _ f _ r).mp z
  · obtain ⟨i,l,f⟩ := d
    exact (t _ l ((ZF.downward h.omega_ord nn).1 _ e _ l) _ f _ r).mp z
  · obtain ⟨i,l,f⟩ := a
    exact (t _ ((ZF.downward h.omega_ord nm).1 _ e _ l) l _ f _ r).mp z

theorem truth_exists (g : syntaxTree M C) (X p : M.obj) :
    ∃ U, table M X p C M.omega U := by
  let q := someQ (someQ (both (.mem 1 5) (both (F.belowF 9 1 3)
    (both (F.tableF 5 6 7 8 9 1 0) (cell 0 3 2)))))
  let v := push M.omega (push M.empty (push X (push p fun _ => C)))
  obtain ⟨U,f⟩ := tabulate h X C (recorded M X p C) q v (by
    intro c s z
    have e := fun n T => F.table_ok h (push T (push n (push s (push c (push z v))))) 5 6 7 8 9 1 0 rfl rfl
    simp only [q,some_ok,both_ok,mem_ok,F.below_ok h _,e,cell_ok _ h,push,v,recorded,nat])
  refine ⟨U,?_⟩
  rintro c ⟨i,ni,t⟩ s u
  obtain ⟨T,d⟩ := finite_tables h g X p _ (h.succ_nat ni)
  have e : ∀ c, below M C (M.succ i) c → ∀ s, env M X s → (M.atPair T c s ↔ M.atPair U c s) :=
    fun c b s v => (recorded_iff h g (h.succ_nat ni) d b v).symm.trans (f _ _ b _ v).symm
  obtain ⟨_,k,a,b,rfl,y⟩ := g _ _ t
  have z : below M C (M.succ i) (node M k a b) := ⟨i,(h.succ_iff ..).mpr (.inl rfl),t⟩
  rw [← e _ z _ u,d _ z _ u,node_test h,node_test h]
  refine locality h y u ?_
  rintro _ ⟨j,l,r⟩
  exact e _ ⟨j,(h.succ_iff ..).mpr (.inr l),r⟩

theorem truth_unique (g : syntaxTree M C)
    (v : table M X p C M.omega T) (u : table M X p C M.omega U)
    {c s : M.obj} (y : below M C M.omega c) (a : env M X s) :
    M.atPair T c s ↔ M.atPair U c s := by
  obtain ⟨i,l,e⟩ := y
  exact compare_tables h g h.omega_ord h.omega_ord v u i l l c e s a
end Brief824.Relative
