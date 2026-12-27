import StageTest824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {X p C D n c s T U a b k : M.obj}
include h

theorem sons (g : syntaxTree M C) (t : below M C n (node M k a b)) :
    ∃ i, M.mem i n ∧ legal M C i k a b := by
  obtain ⟨i,u,v⟩ := t
  obtain ⟨_,k',a',b',z,e⟩ := g _ _ v
  obtain ⟨rfl,rfl,rfl⟩ := node_inj h z
  exact ⟨_,u,e⟩

theorem locality (e : legal M C n k a b) (es : env M X s)
    (v : ∀ t, below M C n t → ∀ r, env M X r → (M.atPair T t r ↔ M.atPair U t r)) :
    rule M X p T s k a b ↔ rule M X p U s k a b := by
  refine or_congr Iff.rfl (or_congr (and_congr_right ?_) (and_congr_right ?_))
  · intro z
    subst k
    have b' : below M C n a ∧ below M C n b := by
      rcases e with ⟨(m|m|m),_⟩|⟨_,q⟩|⟨m,_⟩
      · exact False.elim (by have := number_inj h m; contradiction)
      · exact False.elim (by have := number_inj h m; contradiction)
      · exact False.elim (by have := number_inj h m; contradiction)
      · exact q
      · exact False.elim (by have := number_inj h m; contradiction)
    exact imp_congr (v _ b'.1 _ es) (v _ b'.2 _ es)
  · intro z
    subst k
    have b' : below M C n a := by
      rcases e with ⟨(m|m|m),_⟩|⟨m,_⟩|⟨_,q,_⟩
      · exact False.elim (by have := number_inj h m; contradiction)
      · exact False.elim (by have := number_inj h m; contradiction)
      · exact False.elim (by have := number_inj h m; contradiction)
      · exact False.elim (by have := number_inj h m; contradiction)
      · exact q
    exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun _ =>
      imp_congr_right fun g => v _ b' _ g.1

theorem tabulate (X : M.obj) (C : M.obj) (P : M.obj → M.obj → Prop)
    (q : Formula) (v : Nat → M.obj)
    (r : ∀ c s a, q.holds M.mem (push s (push c (push a v))) ↔ P c s) :
    ∃ T, ∀ n c, below M C n c → ∀ s, env M X s → (M.atPair T c s ↔ P c s) := by
  obtain ⟨T,e⟩ := h.separation (someQ (someQ (both (ord 2 1 0) q))) v
    (prodBound M (M.sUnion (M.sUnion C)) (M.power (prodBound M M.omega X)))
  refine ⟨T,?_⟩
  rintro n c ⟨i,_,z⟩ s u
  rw [Sets.atPair,e]
  simp only [some_ok,both_ok,ord_ok _ h,push,r]
  constructor
  · rintro ⟨_,c',s',k,t⟩
    obtain ⟨rfl,rfl⟩ := h.ordered_inj k
    exact t
  · exact fun a => ⟨bounded_pair h (h.bound z) (env_bound h u),_,_,rfl,a⟩

theorem stage_step (g : syntaxTree M C) (nn : nat M n) (v : table M X p C n T) :
    ∃ U, table M X p C (M.succ n) U := by
  obtain ⟨U,q⟩ := tabulate h X C (test M X p T) (F.testF 3 4 5 6 7 1 0)
    (push M.omega (push M.empty (push X (push p fun _ => T))))
    (fun _ _ _ => F.test_ok h _ _ _ _ _ _ _ _ rfl rfl)
  have same : ∀ t, below M C n t → ∀ r, env M X r → (M.atPair T t r ↔ M.atPair U t r) :=
    fun t u r m => (v t u r m).trans (q _ t u r m).symm
  refine ⟨U,?_⟩
  intro t b s u
  obtain ⟨i,k,y⟩ := b
  obtain ⟨_,l,a,d,rfl,z⟩ := g _ _ y
  rw [q _ _ ⟨i,k,y⟩ _ u,node_test h,node_test h]
  refine locality h z u ?_
  rintro e ⟨j,ji,m⟩ r f
  have jn : M.mem j n := by
    rcases (h.succ_iff ..).mp k with rfl|e
    · exact ji
    · exact (ZF.downward h.omega_ord nn).1 _ e _ ji
  exact same _ ⟨_,jn,m⟩ _ f

theorem finite_tables (g : syntaxTree M C) (X p : M.obj) :
    ∀ n, nat M n → ∃ T, table M X p C n T := by
  refine h.omega_induction (fun n => ∃ T, table M X p C n T)
    (someQ (F.tableF 2 3 4 5 6 1 0)) (push M.omega (push M.empty (push X (push p fun _ => C))))
    ?_ ?_ ?_
  · intro n
    rw [some_ok]
    exact exists_congr fun _ => F.table_ok h _ _ _ _ _ _ _ _ rfl rfl
  · refine ⟨M.empty,?_⟩
    rintro c ⟨i,z,_⟩
    exact False.elim (h.empty_spec _ z)
  · rintro n nn ⟨T,v⟩
    exact stage_step h g nn v
end Brief824.Relative
