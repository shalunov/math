import IU11121RowsTotalAllocation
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


variable {w₀ e₀ ρ₀ : V.obj}

theorem purify_tests (law : Law V i b μ w₀ e₀ ρ₀)
    (sy : Sigma V.toSets y c) (prod : Product V.toSets i b y c p d)
    (gn : PartialGN V i b μ y c p d) (mf : V.Map f i y)
    (gr : Graph V.toSets i b y p d μ f ν) (tests : FiniteSubset V.toSets S d) :
    ∃ η, Extreme V.toSets d (Graph V.toSets i b y p d μ f) η ∧
      ∀ a, V.mem a S → V.app η a = V.app ν a := by
  have pr := law.1.2.1
  have av := available_from_null pr prod gn mf gr
  obtain ⟨D,cells,fin,cover,rep⟩ := cells_for_tests prod.2.1 tests
  obtain ⟨s,h,alloc⟩ := allocate_cells law sy prod mf gr av cells fin i pr.1.2.1
  obtain ⟨ph,test⟩ := whole_allocation pr prod gr.1 cover alloc
  obtain ⟨η,gη,car⟩ := graph_push pr sy prod ph
  refine ⟨_,selector_extreme pr sy prod ph.1 gη car,?_⟩
  intro a ma
  obtain ⟨J,sub,read⟩ := rep _ ma
  obtain ⟨u,mu,trace,eq⟩ := test a J (tests.1 _ ma) sub read
  exact (car _ _ (tests.1 _ ma) mu trace).trans eq

theorem equal_near {η : V.obj} (cut : Cut V.toSets (V.app ν a)) (eq : V.app η a = V.app ν a)
    (ε : V.obj) (ce : Cut V.toSets ε) (pos : ε ≠ V.empty) :
    IU11121.Near V.toSets a ν η ε := by
  let x : Amount V := ⟨_,cut⟩
  let y : Amount V := ⟨ε,ce⟩
  have y0 : y ≠ 0 := fun h => pos (congrArg Amount.val h)
  have lt : x < x + y := lt_add_of_pos_right x (lt_of_le_of_ne (amount_nonneg y) y0.symm)
  have gap : LT V.toSets x.val (x+y).val := ⟨lt.le,fun e => lt.ne (amount_eq e)⟩
  unfold IU11121.Near
  rw [eq]
  exact ⟨_,_,amount_sum x y,amount_sum x y,gap,gap⟩

theorem dense_from_null (law : Law V i b μ w₀ e₀ ρ₀)
    (sy : Sigma V.toSets y c) (prod : Product V.toSets i b y c p d)
    (gn : PartialGN V i b μ y c p d) (mf : V.Map f i y) :
    DenseExtreme V.toSets d (Graph V.toSets i b y p d μ f) := by
  intro ν gr S ε sub fin ce ne
  obtain ⟨η,ex,eq⟩ := purify_tests law sy prod gn mf gr ⟨sub,fin⟩
  exact ⟨_,ex,fun a ma => equal_near (gr.1.2.2.1 _ (sub _ ma)) (eq _ ma) ε ce ne⟩

end
end IU11121.Spectra.FreshRows
