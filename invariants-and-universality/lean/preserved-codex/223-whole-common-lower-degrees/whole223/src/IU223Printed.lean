import IU223Simultaneous

open IU16410 IU222FO IU223FO.Slice
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500

/-- Common lower degrees, Least-Supports.tex, ls:cor:rnerve.
The support array is fixed before sampling. The cone test uses one
full event for all nonempty finite subfamilies. IndependentSamples
includes arbitrary raw presentations and all internal quotient events. -/
theorem printed_common_lower_degrees_2_2_3 (M : Model.{u}) (ad : AD M)
    (I J a H : M.obj) (c : CountableIn M I) (q : CountableIn M J) (f : Family M I J H) :
    ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧ Least M I J a H S₀ ∧
      Pattern M I J a H S₀ ∧ Intrinsic M I J a H S₀ ∧ Pairs M I J a H S₀ ∧
      (Pairwise M I J a H ↔ Apart M J S₀) ∧
      (Pairwise M I J a H → Samples M I J a H) ∧
      IU223FO.Path.IndependentSamples M I J a H := by
  obtain ⟨S,_,s,e,l,_,_,d,_,intr,p,v,w,u⟩ := common_lower_domain ad c q a f
  exact ⟨S,s,e,l,d.imp (fun _ _ h _ g ne => h.2.1 _ g.1 ne),intr,p,v,w,u⟩

/-- The printed clauses with the witness, positive cones and independent
law tests exposed. Both sides of a pair may use unrelated raw samplers.
The whole countable output vector is tested against each internal set. -/
theorem common_lower_degrees_explicit (M : Model.{u}) (ad : AD M)
    (I J a H : M.obj) (c : CountableIn M I) (q : CountableIn M J) (f : Family M I J H) :
    ∃ S, Supports M I J a H S ∧ EssentialAt M I J a H S ∧ Least M I J a H S ∧
      Typical M I (fun r => ∀ U, M.sub U J → FiniteIn M U → (∃ j, M.mem j U) →
        ((∃ i, ∀ j, M.mem j U → M.mem i (read M S j)) ↔
          ∃ d, (∃ x : Real M, d = degree x) ∧
            (∀ j, M.mem j U → Lower M d (Output M I a (read M H j) r)) ∧
            ¬∀ j, M.mem j U → Positive M I (fun t => Lower M d (Output M I a (read M H j) t)))) ∧
      (∀ I' b H' T, CountableIn M I' → Family M I' J H' → Supports M I' J b H' T →
        law M I J a H = law M I' J b H' → ∀ U, M.sub U J → (∃ j, M.mem j U) →
          (Overlap M S U ↔ Overlap M T U)) ∧
      (∀ j k, M.mem j J → M.mem k J →
        (PairLaw M I a (read M H j) (read M H k) ↔ Disjoint M (read M S j) (read M S k)) ∧
        ∀ L R K T p e, Matches M I a (read M H j) L R → Matches M I a (read M H k) K T →
          Emb M L p → Emb M K e →
          ((∀ B, Typical M I (fun r => M.mem (pairOut M I a (read M H j) (read M H k) r) B) ↔
            Typical M M.omega (fun t =>
              M.mem (M.ordered (Raw M R (copy M L p 0 t)) (Raw M T (copy M K e 1 t))) B)) ↔
            Disjoint M (read M S j) (read M S k))) ∧
      (Pairwise M I J a H ↔ Apart M J S) ∧
      (∀ L R p e L' R' p' e', Lift M I J a H L R → Emb M L p → Emb M J e →
        Lift M I J a H L' R' → Emb M L' p' → Emb M J e' →
        IU223FO.Path.rawLaw M J L R p e = IU223FO.Path.rawLaw M J L' R' p' e') ∧
      (Pairwise M I J a H → JointLaw M I J a H ∧
        ∀ L R p e, Lift M I J a H L R → Emb M L p → Emb M J e →
          law M I J a H = IU223FO.Path.rawLaw M J L R p e ∧
          ∀ B, Typical M I (fun r => M.mem (vector M I J a H r) B) ↔
            Typical M M.omega (fun t => M.mem (rawVector M J L R p e t) B)) ∧
      IU223FO.Path.IndependentSamples M I J a H := by
  obtain ⟨S,s,h,l,t,intr,p,v,k,u⟩ := printed_common_lower_degrees_2_2_3 M ad I J a H c q f
  refine ⟨S,s,h,l,t.imp (fun _ _ z _ b d ne => z _ ⟨b,d⟩ ne),intr,p,v,?_,?_,u⟩
  · intro L R p e L' R' p' e' x y z
    exact (u.2 L R p e x y z).2.1 L' R' p' e'
  intro pair
  refine ⟨(k pair).1,?_⟩
  intro L R p e x y z
  have eq := (u.2 L R p e x y z).2.2.2.2 pair
  exact ⟨eq,(IU223FO.Path.joint_eq f).mpr eq⟩

end IU223FO
