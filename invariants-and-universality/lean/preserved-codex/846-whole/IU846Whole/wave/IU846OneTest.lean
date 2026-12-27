import IU846Crossing

/-! The two raw tests are constructed before either law is supplied.
Bind the single common test on the original quotient and prior space. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K L : M}

theorem actualTests (h : d.Inputs K) (hl : d.fair L) :
    ∃ T V, d.test L T ∧ d.test L V ∧ ∀ x, E x d.C → rawSuccess d T V x := by
  obtain ⟨T,tt,ot,_⟩ := Machine.capitalDetector h hl
  obtain ⟨V,tv,cv⟩ := Dense.categoryTest h hl
  exact ⟨T,V,tt,tv,fun x xc => ⟨ot x xc,cv x xc⟩⟩

theorem sameTest (h : d.Inputs K) (q : DegreeMap d) :
    ∃ L U, d.fair L ∧ d.test L U ∧
    ∀ P Q, MartinLaw d P → BaireLaw d Q →
      (∀ x, E x d.C → dualRow d P Q U x) ∧
      ∀ N, d.prob d.Y N → d.represented N →
        ∀ D W X Y S a b, d.prob d.Y D → Components d N P Q D W X Y S a b →
          d.AE L (reflectedAt d N P Q D W U a b) ∧
          ∃ m e, d.plus a b e ∧ attained d L U N P Q D W m e := by
  obtain ⟨L,hl⟩ := fair h
  obtain ⟨T,V,tt,tv,raw⟩ := actualTests h hl
  obtain ⟨U,tu,_,_,all⟩ := jointReflection h hl q tt tv
  refine ⟨L,U,hl,tu,?_⟩
  intro P Q mp bq
  obtain ⟨hit,ev⟩ := all P Q mp bq
  refine ⟨fun x xc => hit x xc (raw x xc),?_⟩
  intro N pn rep D W X Y S a b pd c
  obtain ⟨ae,res⟩ := ev N pn rep D W X Y S a b pd c
  exact ⟨ae.mono (fun x xc go => go (raw x xc)),res raw⟩

end IU846
