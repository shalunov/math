import IU846Mixtures

/-! One fair law and one test are chosen before the two laws, the
represented input, both weights, and every competing probability. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU846.Weight
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

def evaluation (d : Data M) (L U P Q : M) :=
  (∀ x, E x d.C → dualRow d P Q U x) ∧
  ∀ N, d.prob d.Y N → d.represented N →
    ∀ u v s, d.plus u v s → le s d.I →
      (∃! w, d.plus w s d.I) ∧
      ∀ w, d.plus w s d.I →
        (∃! D, affine d N P Q w u v D) ∧
        ∀ D, affine d N P Q w u v D →
          ∃ W, multiple d N w W ∧ d.largest D W ∧ ap W d.Y w ∧
            d.Optimal L D U s ∧ attained d L U N P Q D W w s ∧
            d.AE L (reflectedAt d N P Q D W U u v)

theorem evaluate (h : d.Inputs K) (q : DegreeMap d) :
    ∃ L U, d.fair L ∧ d.test L U ∧
      ∀ P Q, MartinLaw d P → BaireLaw d Q → evaluation d L U P Q := by
  obtain ⟨L,U,hl,tu,all⟩ := sameTest h q
  refine ⟨L,U,hl,tu,?_⟩
  intro P Q mp bq
  obtain ⟨hit,ev⟩ := all _ _ mp bq
  refine ⟨hit,?_⟩
  intro N pn rep u v s uv bound
  refine ⟨complement h uv.2.2.1 bound,?_⟩
  intro w ws
  obtain ⟨A,W,X,Y,S,aff,mw,_,_,c,ww⟩ := construct h pn mp.1 bq.1 uv ws
  have unique := fun D (ad : affine d N P Q w u v D) => affineUnique h pn mp.1 bq.1 ad aff
  refine ⟨⟨A,aff,unique⟩,?_⟩
  intro D ad
  obtain rfl := unique D ad
  obtain ⟨ae,m,e,sum,res⟩ := ev N pn rep _ _ _ _ _ _ _ ad.1 c
  obtain rfl := plusUnique h uv sum
  obtain rfl := apUnique mw.1.1 ww res.2.1
  exact ⟨W,mw,res.1,ww,res.2.2.2.1,res,ae⟩

end IU846
