import IU13BSparseSeparation

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable {O : IU11121.Forcing.Order M.toSets} (L : Presentation P) (B₀ : Presentation O)

variable {yes : Bool} {θ : Formula}

theorem order_of_decoded (d : Decoded M yes θ w x y T C E r K f U b t) : Ordered M C E := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,o,_⟩ := d
  exact o

theorem Decoded.limits [Countable M.obj]
    (d : Decoded M yes θ w x y T C E r K f U b t) (v : Barrier L) :
    ¬M.mem L.carrier T ∧
    (∀ W, ¬Ready M L.carrier W T) ∧
    (∀ R, Samples L (presentation (order_of_decoded d)) R →
      ∃ G, Generic P G ∧ ∀ Z, Generic (poset (order_of_decoded d)) Z →
        Pull M L.carrier R Z ≠ G) := by
  obtain ⟨i,h⟩ := v.2 T d.1 (sym_bound d.2.1)
  exact ⟨i,fun _ a => i a.2.1,h _ _ d.2.2.2.2.2.2.1⟩

theorem Decoded.no_global_hull [Countable M.obj]
    (d : Decoded M yes θ w x y T C E r K f U b t)
    {π τ : Formula} (sys : System M A B H D π τ) : ¬Ready M A B T := by
  obtain ⟨J,h⟩ := cut_exists M A (M.succ M.empty)
  obtain ⟨m,l,i,_⟩ := (cut_barrier sys ((M.mem_succ _ _).mpr (.inr rfl)) h).1
  rw [graph_carrier] at l
  intro a
  have s : M.sub J A := fun _ e => ((h _).mp e).1
  exact uncountable_reals M (ZFCModel.trans ⟨m,l,i⟩ (ZFCModel.trans (sub_bound s)
    (ZFCModel.trans (sub_bound (d.1 _ a.2.1)) (sym_bound d.2.1))))

end IU13B1.Sparse
