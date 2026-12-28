import IU13BTraceEnlarge

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Reading
open IU13B2.Dyadic.InternalTree.Rise IU13B2.Dyadic.InternalTree.Construction
open IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge.Projective.Short
variable {π τ Z Q : M.obj} {φ ψ : Formula}

open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Rank
open IU13B2.Dyadic.FirstTrace IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {J L₀ R₀ P₀ : M.obj}

/-- Every positive cut sees the literal graph of the first projection
of a generic triple filter. No assumption about the continuation. -/
theorem true_graph [Countable M.obj] (sys : System M S L₀ T D φ ψ)
    (i : M.mem a M.omegaTwo) (h : M.mem M.empty a) (c : Cut M S a J)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G)
    (k : Cut M S M.empty Q) (u : Cut M S (M.succ M.empty) R)
    (b : BaseGraph N Q R f) :
    ∃ H, ∃ y : Generic (internalOrder sys.iter.orderOn) H, segment M H J = G ∧
      ∃ s : Cross.Stage M S L₀ T D Q R M.empty,
      ∃ A : Stock (s.world y), ∃ z : Generic (tripleOrder A) (s.active y A),
      let e := checkInclusion s.site (s.before y)
      let j := factor_first z
      Function.Surjective e.j ∧ ∀ x t, real M x → real M t →
        ((extension N g).atPair (g.name f) (check N g x) (check N g t) ↔
          (Ext j).atPair (IU13B2.Dyadic.F j) (ck j (e.j x)) (ck j (e.j t))) := by
  obtain ⟨H,y,v⟩ := enlarge_filter sys.iter i c g
  obtain ⟨s,_,_,_,_,w⟩ := mount sys (M.laws.omegaTwo_spec.1.1.1 _ i _ h) k u
  obtain ⟨A⟩ := stock_exists (s.world y)
  obtain ⟨_,_,_,tab,_,z,_⟩ := w.evaluated y A
  refine ⟨H,y,v,s,A,z,(root_name s y).2,?_⟩
  intro x t hx ht
  apply (b g _ _ hx ht).trans
  apply Iff.trans _ (graph_at s y A tab z x t).symm
  have sub : M.sub (M.succ M.empty) a := by
    intro x hx
    rcases (M.mem_succ _ _).mp hx with l|rfl
    · exact (M.laws.empty_spec _ l).elim
    exact h
  constructor
  · rintro ⟨p,q,d⟩
    rw [←v] at q
    exact ⟨p,q.1,d⟩
  rintro ⟨p,q,d⟩
  exact ⟨p,v ▸ (show p ∈ segment M H J from ⟨q,cut_inside u c sub _ d.1⟩),d⟩

end IU13B1.TraceName
