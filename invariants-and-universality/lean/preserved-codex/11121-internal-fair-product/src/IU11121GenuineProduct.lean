import IU11121GroundMeasure
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

/-- The same product and its generic extension, including the original
condition tests and finite bit readouts. -/
def Randomized (V : ZFCModel.{0}) (k : V.obj) :=
  ∃ j x b c f g, Construction V k j x b c f g ∧ FairProduct V.toSets k j x b g ∧
    ∃ B : ZFCModel.{0}, Countable B.obj ∧
      ∃ E : RandomOver V B k, E.bits = j ∧ E.space = x ∧ E.events = b ∧ E.ν = g ∧
        ∃ F, B.Map F (E.old j) B.two ∧
          (∀ i v, V.mem i j → V.mem v V.two →
            (B.app F (E.old i) = E.old v ↔
              ∃ D, B.mem (E.old D) E.G ∧ Forcing.BitEvent V.toSets x i v D)) ∧
          ∀ u a e, FiniteSubset V.toSets u j → V.Map a u V.two →
            Cylinder V.toSets x u a e → B.mem (E.old e) E.G →
            ∀ i, V.mem i u → B.app F (E.old i) = E.old (V.app a i)

theorem random_product (V : ZFCModel.{0}) [Countable V.obj] (k : V.obj) :
    Randomized V k := by
  obtain ⟨j,x,b,c,f,g,h⟩ := internal_product V k
  exact ⟨j,x,b,c,f,g,h,h.complete,Extension.native_product h.complete⟩

theorem actual_random_over (V : ZFCModel.{0}) [Countable V.obj] (k : V.obj) :
    ∃ B : ZFCModel.{0}, Countable B.obj ∧ ∃ E : RandomOver V B k,
      FairProduct V.toSets k E.bits E.space E.events E.ν ∧
      ∀ p, V.Map p V.omega E.events →
        ∃ s y c r q d e, V.sub s E.bits ∧ V.AtMost s V.omega ∧ Algebra V s y c ∧
          Meas V.toSets E.space E.events y c r ∧ Restricts V E.space s r ∧ V.Map q V.omega c ∧
          (∀ n, V.mem n V.omega → Pre V.toSets E.space r (V.app q n) (V.app p n)) ∧
          V.mem d c ∧ UnionSeq V.toSets q d ∧ V.mem e E.events ∧ UnionSeq V.toSets p e ∧
          Pre V.toSets E.space r d e := by
  obtain ⟨j,x,b,_,_,g,_,fair,T,ct,E,ej,ex,eb,eg,_⟩ := random_product V k
  refine ⟨T,ct,E,?_⟩
  rw [ej,ex,eb,eg]
  exact ⟨fair,fun _ m => sequence_readout (V := V) (j := j) (x := x)
    (b := b) ⟨fair.2.1,fair.2.2.1⟩ m⟩

theorem product_indices (V : ZFCModel.{0}) :
    (∃ j x b g, FairProduct V.toSets V.empty j x b g) ∧
    (∃ j x b g, FairProduct V.toSets V.omegaOne j x b g) ∧
    ∃ j x b g, FairProduct V.toSets V.omegaTwo j x b g :=
  ⟨empty_product V,fair_product V V.omegaOne,fair_product V V.omegaTwo⟩

theorem random_ground (cons : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧ (∀ k, Randomized V k) ∧
      Randomized V V.omegaOne ∧ Randomized V V.omegaTwo := by
  obtain ⟨W,h,_,_,_,_⟩ := Extension.native_reduction cons
  exact ⟨W,h,random_product W,random_product W W.omegaOne,random_product W W.omegaTwo⟩

end
end IU11121.ProductSpace

