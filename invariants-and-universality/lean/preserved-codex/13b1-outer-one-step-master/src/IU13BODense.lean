import IU13BORepresentatives

/-! Every dense set of the small second forcing has a set of representatives
whose commitments are decided at a single first condition. This is used
for actual dense sets, without a maximal antichain refinement axiom. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
    {K : Set P.Conditions} {F : C → C} {D : Z}

theorem ground_offers (hc : carrier number (stock A B U V) ∈ M)
    (sep : Separates M) (hg : Generic P K) (u : Align P K F)
    (hd : D ∈ extension P K) (sub : D ⊆ seconds (extension P K)) :
    ∃ Y ∈ M, Represents Y D ∧ ∃ b, Carries P K b ∧ Covers b Y := by
  obtain ⟨τ,ht,_,rfl⟩ := (mem_extension P K D).mp hd
  let S := stock A B U V
  obtain ⟨p,hp,s⟩ := all_offers hc sep hg ht
  obtain ⟨b,kb,eb⟩ := extract A hp
  obtain ⟨L,ml,l⟩ := pull_name P B sep hc ht
  have cv : Params M [L,carrier number S,p.val] :=
    cons (cons (cons (by simp [Params]) (P.down P.carrier_mem p.property)) hc) ml
  have base := B.checkFragment P
  have box := base.sUnion (base.sUnion hc)
  have cut' : DecisionFormula.Separate M (sUnion (sUnion (carrier number S)))
      (fun z => pair p.val z ∈ carrier number S ∧ pair p.val z ∈ L) :=
    cut P B sep _ cv _ Factor.Form.restrict_ok box
  obtain ⟨Y,my,r⟩ := cut'
  have below (z) (m : z ∈ Y) := ((r z (P.down my m)).mp m).2
  refine ⟨Y,my,⟨?_,?_⟩,b,kb,?_⟩
  · intro z m
    obtain ⟨w,j⟩ := below z m
    have h := (ground_atomic_mem P B hg (checkName_mem P base (P.down my m)) ht).mpr
      ⟨p,hp,(l p _ w).mp j⟩
    rwa [val_checkName P K hg.nonempty] at h
  · intro t m
    have o := true_offer hc (decision_clauses (P := P) B sep) hg u ht t
      (second_iff.mp (sub m)) m
    obtain ⟨q,g,e,f⟩ := s _ (mem_omegaSet (number t.s)) o
    have j : q ∈ S.pool := show graph q.a ∈ P.carrier by rw [g]; exact p.property
    have y := @cpair S q j
    rw [g] at y
    exact ⟨q.b,(r _ (P.down box (snd_bound y))).mpr
      ⟨snd_bound y,y,(l p _ y).mpr f⟩,id_inj e⟩
  · intro c m
    obtain ⟨q,t⟩ := mem_range.mp (below _ m).1
    obtain ⟨w,j⟩ := pair_inj.mp t
    have eq : q.val.a = b := graph_inj (w.trans eb.symm)
    rw [← eq,← snd_inj j]
    exact q.val.ok

theorem dense_wide (hc : carrier number (stock A B U V) ∈ M)
    (ho : order number (stock A B U V) ∈ M) (sep : Separates M) (rep : Replaces M)
    (hg : Generic P K) (u : Align P K F) (hd : D ∈ extension P K)
    (sub : D ⊆ seconds (extension P K)) (dense : DenseSecond (extension P K) F D) :
    ∃ a, Carries P K a ∧ Wide a D := by
  let g : Ground := ⟨M,P,B,U⟩
  obtain ⟨Y,my,y,b,kb,cov⟩ := ground_offers hc sep hg u hd sub
  let first : Second := ⟨⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩,∅⟩
  obtain ⟨_,w,_⟩ := y.predense sub dense first (by simp [Allowed,first])
  have sy : Y ⊆ seconds (extension P K) := fun _ h => sub (y.1 h)
  obtain ⟨v,mv,t⟩ := choose_stems (g := g) sep rep my sy w
  have mr := range_mem P (B.checkFragment P) U mv
  have z := t.trans y
  have cm : Covers b (range (sndCode ∘ v)) := fun c l => cov c (t.1 l)
  obtain ⟨a,ka,_,c,safe⟩ := nonfailure hc ho sep hg u mr (fun _ l => sub (z.1 l))
    (z.predense sub dense) kb cm
  have wide := wide_from_code (g := g) A sep rep ka.choose (serial_mem g sep rep mv) rfl c safe
  refine ⟨a,ka,fun L r t => ?_⟩
  obtain ⟨q,m,p⟩ := wide L r t
  exact ⟨q,z.1 m,p⟩

end IU13B.Outer
