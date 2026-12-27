import IU11122RationalCoverCost
import IU11121DisjointParts

set_option maxHeartbeats 8000000
set_option maxRecDepth 3200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t y u v w z p q r s l i n : V.obj}
variable {A B C U K H E G T : V.obj}

/-- Separate the union in S by graph witnesses. The union of a cover
may be larger than A. -/
theorem open_cover_union (sig : Sigma V.toSets S c)
    (cov : OpenCover V K H c A p E) :
    ∃ B, V.mem B c ∧ UnionSeq V.toSets E B ∧ V.sub A B := by
  have mE := cov.1.2.1
  have hits : Hits V A E := (hits_iff (V := V) mE).mpr cov.2
  obtain ⟨B,hB⟩ := V.cut S (push V.omega (V.env E))
    (fun z => ∃ i a, V.mem i (z 1) ∧ V.atPair (z 2) i a ∧ V.mem (z 0) a)
    (by int16410)
  have test (y) : V.mem y B ↔ ∃ i a, V.mem i V.omega ∧ V.atPair E i a ∧ V.mem y a := by
    apply (hB y).trans
    apply and_iff_right_of_imp
    rintro ⟨i,a,_,ia,ya⟩
    exact (V.laws.power_spec _ _).mp (sig.1 _ (pair_domain mE ia).2) _ ya
  have un : UnionSeq V.toSets E B := (union_iff (V := V) mE).mp test
  exact ⟨B,sig.2.2.2 _ _ mE un,un,fun y my => (test y).mpr (hits y my)⟩

/-- Two measurable events have a measurable union, using an internal
sequence with first value u and all subsequent values v. -/
theorem prefix_event_pair (sig : Sigma V.toSets S c) (mu : V.mem u c) (mv : V.mem v c) :
    ∃ t, V.mem t c ∧ UnionOf V.toSets u v t := by
  obtain ⟨f,mf,init,rest⟩ := first_then_constant mu mv
  obtain ⟨t,mt,un⟩ := union_event sig mf
  refine ⟨t,mt,fun y => (un y).trans ?_⟩
  constructor
  · rintro ⟨n,mn,my⟩
    by_cases h : n = V.empty
    · rw [h,init] at my
      exact .inl my
    rw [rest _ mn h] at my
    exact .inr my
  rintro (m|m)
  · exact ⟨_,V.laws.infinity.1.1,by rw [init]; exact m⟩
  have one := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  exact ⟨_,one,by rw [rest _ one (V.succ_ne _)]; exact m⟩

/-- The state at n is exactly the union of E(i) for i in n. The
successor adds E(n), on the same clock as Totals. -/
theorem measurable_prefixes (sig : Sigma V.toSets S c) (mE : V.Map E V.omega c) :
    ∃ f, Prefixes V c E f ∧ ∀ n, V.mem n V.omega →
      ∀ y, V.mem y (V.app f n) ↔ ∃ i, V.mem i n ∧ V.mem y (V.app E i) := by
  have em : V.mem V.empty c := sig.2.2.1 _ _ _ sig.2.1 sig.2.1
    (fun y => iff_of_false (V.laws.empty_spec y) (fun h => h.2 h.1))
  obtain ⟨W,prod⟩ := V.cartesian V.omega c
  obtain ⟨R,rel⟩ := V.relate W c (V.env E) (fun z =>
    ∃ n a e, z 0 = V.ordered n a ∧ V.atPair (z 2) n e ∧ UnionOf V.toSets a e (z 1))
    (by unfold UnionOf; int16410)
  obtain ⟨g,mg,sel⟩ := select rel (by
    intro w mw
    obtain ⟨n,a,mn,ma,eq⟩ := (prod w).mp mw
    have row := mE.2 _ mn
    obtain ⟨t,mt,un⟩ := prefix_event_pair sig ma row.1
    exact ⟨t,mt,n,a,_,eq,row.2,un⟩)
  obtain ⟨f,mf,init,step⟩ := indexed_step (V := V) prod mg em
  have pref : Prefixes V c E f := by
    refine ⟨mf,init,?_⟩
    intro n mn
    obtain ⟨i,a,e,eq,ie,un⟩ := sel _ ((prod _).mpr ⟨n,_,mn,(mf.2 _ mn).1,rfl⟩)
    change V.ordered n (V.app f n) = V.ordered i a at eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    change V.atPair E n e at ie
    rw [step _ mn,map_at mE ie]
    exact un
  exact ⟨f,pref,fun n mn => (joined_iff (V := V) mE mn).mp (pref.read mE n mn)⟩

end
end IU11122
