import IU13BOMaster

/-! Intersecting an outer triple filter with the smaller pool. For two
members of the trace the stem of any common extension, with the two
old graphs and commitments joined, is a common extension in the trace. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
    {K : Set P.Conditions} {F : C → C} {D : Z}
variable {S U' : Stock} {W : Z} {Q : InternalForcing W}
  {c : carrier number S ∈ M} {o : order number S ∈ M}
  {d : carrier number U' ∈ W} {f : order number U' ∈ W}

theorem pool_up {A' : Assigned Q} {B' : ModelsGround W} {V' : ModelsRead W}
    {N : SequenceFragment W} (sub : M ⊆ W) :
    (stock A B U V).pool ⊆ (stock A' B' N V').pool := by
  intro p hp
  obtain ⟨m,⟨w,mw,e⟩,a⟩ := (A.carrier (graph p.a)).mp hp
  exact (A'.carrier _).mpr ⟨sub m,⟨w,sub mw,e⟩,a⟩

theorem restrict_common {r p q : R} (hp : p ∈ S.pool) (hq : q ∈ S.pool)
    (l : r.Ext p) (u : r.Ext q) :
    ∃ t ∈ S.pool, r.Ext t ∧ t.Ext p ∧ t.Ext q := by
  have h (x y z : C) (a : p.a.val x = some y) (b : q.a.val x = some z) : y = z :=
    Option.some.inj ((l.1 _ _ a).symm.trans (u.1 _ _ b))
  have a := p.a.join_left q.a
  have b := Assignment.join_right h
  let v : Second := ⟨r.b.s,p.b.H ∪ q.b.H⟩
  have ok : Dom (p.a.join q.a) v := fun x hx =>
    (Finset.mem_union.mp hx).elim (fun w => stronger a (p.ok _ w)) (fun w => stronger b (q.ok _ w))
  have e : r.a.Ext (p.a.join q.a) := by
    apply graph_ext.mp
    rw [graph_join h]
    intro z hz
    exact (mem_union.mp hz).elim (fun w => graph_ext.mpr l.1 w) (fun w => graph_ext.mpr u.1 w)
  exact ⟨⟨_,v,ok⟩,S.merge _ hp _ hq h,
    ⟨e,le_rfl,Finset.union_subset l.2.2.1 u.2.2.1,fun _ _ => rfl,
      fun _ i j => (Nat.not_lt.mpr i j).elim⟩,
    ⟨a,l.2.1,Finset.subset_union_left,l.2.2.2⟩,b,u.2.1,Finset.subset_union_right,u.2.2.2⟩

namespace Syntax
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def meet : Formula :=
  (fun (X O D a z : Tm) => either (Eb D fun b => member (op z b) O)
    (negation (Eb X fun t => both (member (op t z) O) (member (op t a) O))))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) 5
theorem meet_ok : meet.Scoped 5 := by decide
end Syntax

theorem hit_predense (B : ModelsGround M) (sep : Separates M)
    {G : Set P.Conditions} (hg : Generic P G) {p : P.Conditions} (hp : p ∈ G)
    (md : D ∈ M) (sub : D ⊆ P.carrier)
    (dense : ∀ r : P.Conditions, P.le r p →
      ∃ q : P.Conditions, q.val ∈ D ∧ ∃ t : P.Conditions, P.le t r ∧ P.le t q) :
    ∃ q ∈ G, q.val ∈ D := by
  have cv : Params M [p.val,D,P.orderCode,P.carrier] :=
    cons (cons (cons (cons (by simp [Params]) P.carrier_mem) P.order_mem) md)
      (P.down P.carrier_mem p.property)
  have cut' : DecisionFormula.Separate M P.carrier (fun z =>
      (∃ b ∈ D, pair z b ∈ P.orderCode) ∨
      ¬ ∃ t ∈ P.carrier, pair t z ∈ P.orderCode ∧ pair t p.val ∈ P.orderCode) :=
    cut P B sep _ cv _ Syntax.meet_ok P.carrier_mem
  obtain ⟨Y,my,k⟩ := cut'
  have sy : Y ⊆ P.carrier := fun _ h => ((k _ (P.down my h)).mp h).1
  have d (z : P.Conditions) : ∃ t : P.Conditions, P.le t z ∧ t.val ∈ Y := by
    by_cases h : ∃ r ∈ P.carrier, pair r z.val ∈ P.orderCode ∧ pair r p.val ∈ P.orderCode
    · obtain ⟨r,m,u,l⟩ := h
      obtain ⟨q,hq,t,a,b⟩ := dense ⟨r,m⟩ l
      exact ⟨t,P.trans (q := ⟨r,m⟩) a u,(k _ (P.down P.carrier_mem t.property)).mpr
        ⟨t.property,.inl ⟨_,hq,b⟩⟩⟩
    · exact ⟨z,P.refl z,(k _ (P.down P.carrier_mem z.property)).mpr ⟨z.property,.inr h⟩⟩
  obtain ⟨z,hz,m⟩ := hg.meets my sy d
  obtain ⟨r,_,a,b⟩ := hg.directed hz hp
  obtain ⟨q,hq,u⟩ := (((k _ (P.down my m)).mp m).2).resolve_right
    (fun no => no ⟨_,r.property,a,b⟩)
  exact ⟨⟨q,sub hq⟩,hg.upward hz u,hq⟩

end IU13B.Outer
