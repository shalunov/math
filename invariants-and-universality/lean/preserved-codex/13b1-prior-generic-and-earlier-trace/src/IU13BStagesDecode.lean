import IU13BStagesLaw

namespace IU13B1.PrefixFilter
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f i j k m n p q r s t u v w x y : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}

open IU13B1.Stretch
variable {π₀ E₀ S₀ J : M.obj}

open IU11121.Forcing.Syntax IU13B.ModelBT.Wadge.Projective.Candidate


theorem Rules.projections (ord : M.Ordinal d) (o : Ordered M C E)
    (h : Rules M C E d) : Projections M C E := by
  constructor
  intro a ha p q hp pq
  rcases M.ord_compare (ord_mem M.laws.omegaTwo_spec.1.1 ha) ord with large|small
  · have eq : p = q := by
      apply M.laws.ext
      intro t
      rw [pq]
      refine ⟨fun m' => ⟨m',?_⟩,And.left⟩
      obtain ⟨x,v,iv,l⟩ := (h _ hp).1 _ m'
      exact ⟨x,v,iv,large _ l⟩
    subst q
    exact ⟨hp,o.1 _ hp,fun _ _ _ l => l,fun _ sz _ l => ⟨_,sz,l,o.1 _ sz⟩⟩
  obtain ⟨s,hs,pr,l,rest⟩ := (h _ hp).2 _ small
  obtain rfl := M.laws.ext _ _ (fun t => (pq t).trans (pr t).symm)
  exact ⟨hs,l,rest⟩

theorem decoded_rules (M : ZFCModel.{0}) :
    ∃ φ, (∀ s, φ.holds M.mem s ↔ Rules M (s 0) (s 1) (s 2)) ∧
      ∀ T C E d, M.isTrans T → M.mem C T → M.mem E T → M.mem d T → M.Ordinal d →
        Ordered M C E →
        Candidate.Sat M T M.mem (push C (push E (M.env d))) φ → Projections M C E := by
  obtain ⟨φ,sem,abs₀⟩ := rules_formula M 0 1 2
  refine ⟨φ,sem,?_⟩
  intro T C E d tr hc he hd ord o h
  have i' : Inside M T (M.env d) := fun _ => hd
  exact Rules.projections ord o
    (abs₀ _ tr _ (Certificate.extend (Certificate.extend i' he) hc) h)

end IU13B1.PrefixFilter
