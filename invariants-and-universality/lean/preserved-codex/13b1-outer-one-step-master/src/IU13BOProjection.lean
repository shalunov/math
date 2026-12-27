import IU13BOAntichain

/-! The projected filter is literally the chosen small first generic.
All coordinates belong to the original coded posets. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
    {K : Set P.Conditions} {F : C → C} {D : Z}
variable {hc : carrier number (stock A B U V) ∈ M} {ho : order number (stock A B U V) ∈ M}
variable {W : Z} {Q : InternalForcing W} {S : Stock}
    {d : carrier number S ∈ W} {f : order number S ∈ W}
    {G : Set (poset number Q d f).Conditions}

theorem projected_trace (bg : ModelsGround W) (sep : Separates W)
    (sub : M ⊆ W) (up : (stock A B U V).pool ⊆ S.pool)
    {q : R} (dom : ∀ x, q.a.val x ≠ none ↔ tape x ∈ M)
    (chosen : ∀ t : P.Conditions, t ∈ K ↔ t.val ⊆ graph q.a)
    (hg : Generic (poset number Q d f) G) (hq : q ∈ liftFilter G) :
    project P (liftFilter (trace P hc ho G)) = K := by
  have b := generic_meets bg (cut_clauses (P := Q) bg sep) (sub U.omega_mem) hg
  ext t
  rw [chosen]
  constructor
  · rintro ⟨p,⟨hp,h⟩,l⟩
    obtain ⟨r,_,a,c⟩ := b.directed hq ((trace_iff hp).mp h)
    have e : q.a.Ext p.a := by
      intro x y u
      have mx := (old_pair P ⟨graph p.a,hp⟩ (mem_graph.mpr u)).1
      cases k : q.a.val x with
      | none => exact ((dom x).mpr mx k).elim
      | some z => exact (a.1 _ _ k).symm.trans (c.1 _ _ u)
    exact fun _ m => graph_ext.mpr e (l m)
  · intro l
    obtain ⟨a,e⟩ := ((A.carrier _).mp t.property).2.2
    let p : R := ⟨a,⟨⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩,∅⟩,by simp⟩
    have hp : p ∈ (stock A B U V).pool := show graph a ∈ P.carrier by rw [e]; exact t.property
    have ep : q.Ext p := by
      refine ⟨graph_ext.mp (show graph a ⊆ graph q.a by rw [e]; exact l),Nat.zero_le _,
        Finset.empty_subset _,fun _ h => (Nat.not_lt_zero _ h).elim,?_⟩
      intro _ _ _ _ h
      exact (Finset.notMem_empty _ h).elim
    exact ⟨p,⟨hp,(trace_iff hp).mpr (b.up hq (up hp) ep)⟩,show t.val ⊆ graph a by
      rw [e]⟩

theorem master_restriction [Countable ↥M] (hc : carrier number (stock A B U V) ∈ M)
    (ho : order number (stock A B U V) ∈ M) (sep : Separates M) (rep : Replaces M)
    (p : R) (hp : p ∈ (stock A B U V).pool) :
    ∃ q : R, q.Ext p ∧ q.b = p.b ∧ (∀ x, q.a.val x ≠ none ↔ tape x ∈ M) ∧
      Master M (stock A B U V) q ∧ ∃ K : Set P.Conditions, Generic P K ∧
        graph q.a = sUnion (filterSet P K) ∧
        ∀ (W : Z) (Q : InternalForcing W) (A' : Assigned Q) (B' : ModelsGround W)
          (U' : SequenceFragment W) (V' : ModelsRead W)
          (d : carrier number (stock A' B' U' V') ∈ W)
          (f : order number (stock A' B' U' V') ∈ W),
          M ⊆ W → Separates W → ∀ G, Generic (poset number Q d f) G →
          q ∈ liftFilter G →
            Generic (poset number P hc ho) (trace P hc ho G) ∧
            p ∈ liftFilter (trace P hc ho G) ∧
            project P (liftFilter (trace P hc ho G)) = K := by
  obtain ⟨q,e,s,h,m,K,k,a,t⟩ := master_through hc ho sep rep p hp
  refine ⟨q,e,s,h,m,K,k,a,?_⟩
  intro W Q A' B' U' V' d f sub outer G hg hq
  have up : (stock A B U V).pool ⊆ (stock A' B' U' V').pool := pool_up sub
  have z := generic_meets B' (cut_clauses (P := Q) B' outer) U'.omega_mem hg
  exact ⟨trace_generic U'.omega_mem B' outer sub up m hg hq hp e,
    ⟨hp,(trace_iff hp).mpr (z.up hq (up hp) e)⟩,
    projected_trace B' outer sub up h (t q.a (fun _ _ l => l)) hg hq⟩

end IU13B.Outer
