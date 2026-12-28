import IU11121RowsRealLift
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


/-- Outer-null graph traces of an arbitrary internal relation imply a
null hull for product Lebesgue probability. -/
def PlaneGN (V : ZFCModel.{0}) (i b μ p d ρ : V.obj) :=
  ∀ A, V.sub A p → NullTraces V i b μ i b A →
    ∃ t, V.mem t d ∧ V.app ρ t = V.empty ∧ V.sub A t

/-- The interval version of the partial-graph reading in RS 4.1(b).
The domain and the graph need not be measurable. -/
def PositiveReading (V : ZFCModel.{0}) (i b p d ρ : V.obj) :=
  ∀ F, V.Map F i i → ∃ A T, V.sub A p ∧
    (∀ x v w, V.atPair A x v → V.atPair A x w → v = w) ∧
    IU11122.NoNullHull V d ρ A ∧ Meas V.toSets p d i b T ∧
    ∀ x y, V.atPair A x y → V.app F x = V.app T (V.ordered x y)

theorem trace_reading (law : Law V i b μ p d ρ) (test : PlaneGN V i b μ p d ρ)
    (reading : PositiveReading V i b p d ρ) : IU11122.RealAgreement V := by
  apply signed_agreement law.1
  intro F mf
  obtain ⟨A,T,ap,_,pos,mt,read⟩ := reading _ mf
  by_contra no
  apply pos
  apply test A ap
  intro g mg
  obtain ⟨h,ph⟩ := graph_point law.2.1.1 mg.1
  obtain ⟨k,mk,ek⟩ := measurable_follow (graph_observation law.1.2.1.1 law.2.1 mg ph) mt
  obtain ⟨E,he⟩ := equality_set mf mk.1
  have small : ¬ IU11122.NoNullHull V b μ E := fun h => no ⟨_,_,mk,he,h⟩
  obtain ⟨u,mu,zu,sub⟩ := Classical.byContradiction fun avoid => small avoid
  refine ⟨u,mu,zu,?_⟩
  intro x mx out hit
  apply out
  refine sub x ((he x).mpr ⟨mx,?_⟩)
  rw [ek x mx,ph.2 x mx,read _ _ hit]

end
end IU11121.Spectra.FreshRows
