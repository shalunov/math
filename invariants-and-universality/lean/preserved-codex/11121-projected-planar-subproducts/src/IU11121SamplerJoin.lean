import IU11121SamplerEvents
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

/-- The graph tests for one readout reduce to tests of the original seed.
The latter are still properties to prove in the model supplying the seed. -/
def SeedTests (V : ZFCModel.{0}) (i b l e μ s : V.obj) :=
  ∀ a, V.mem a e →
    (¬ AE V.toSets i b μ (NullSection V i l a) → Hit V.toSets i s a) ∧
    (AE V.toSets i b μ (NullSection V i l a) →
      AE V.toSets i b μ (fun x => ¬ V.mem (V.ordered x (V.app s x)) a))

theorem sampler_read (sam : Sampler V.toSets i b l y c Q w e t) (ms : V.Map s i i) :
    ∃ f, Read V.toSets i y s t f := by
  obtain ⟨A,hA⟩ := V.relate i y (push s (V.env t))
    (fun z => ∃ v u, V.atPair (z 2) (z 0) v ∧ u = V.ordered (z 0) v ∧ V.atPair (z 3) u (z 1))
    (by sets16410)
  obtain ⟨f,mf,ev⟩ := select hA (by
    intro x hx
    have m := sam.2.1.1.2 _ ((sam.1.1 _).mpr ⟨x,_,hx,(ms.2 _ hx).1,rfl⟩)
    exact ⟨_,m.1,_,_,(ms.2 _ hx).2,rfl,m.2⟩)
  refine ⟨f,mf,?_⟩
  intro x hx
  obtain ⟨v,_,sv,rfl,tv⟩ := ev _ hx
  change V.atPair s x v at sv
  rw [map_at ms sv]
  exact (map_at sam.2.1.1 tv).symm

theorem sampler_realization (sig : Sigma V.toSets i b) (sy : Sigma V.toSets y c)
    (prod : Product V.toSets i b y c p d) (sam : Sampler V.toSets i b l y c Q w e t)
    (ms : V.Map s i i) :
    ∃ f, Read V.toSets i y s t f ∧ ∀ μ, SeedTests V i b l e μ s →
      GraphTests V.toSets i b y d μ Q f ∧ Realizes V.toSets i b y p d μ Q f := by
  obtain ⟨f,rf⟩ := sampler_read sam ms
  refine ⟨f,rf,?_⟩
  intro μ seed
  have test (a) (ha : V.mem a d) :
      (¬ AE V.toSets i b μ (VerticalNull V.toSets y Q a) → Hit V.toSets i f a) ∧
      (AE V.toSets i b μ (VerticalNull V.toSets y Q a) →
        AE V.toSets i b μ (fun x => ¬ V.mem (V.ordered x (V.app f x)) a)) := by
    obtain ⟨v,_,_,hv,_,_,_,_,sec,read⟩ := sampler_events sig sy prod sam ha
    rw [sec μ,(read s f ms rf).1,(read s f ms rf).2 μ]
    exact seed v hv
  have tests : GraphTests V.toSets i b y d μ Q f :=
    ⟨fun a ha => (test a ha).1,fun a ha => (test a ha).2⟩
  exact ⟨tests,internal_two_tests V.laws sy prod rf.1 tests⟩

end
end IU11121.Spectra
