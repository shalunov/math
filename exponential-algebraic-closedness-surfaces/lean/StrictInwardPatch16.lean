module
public import StrictFrozenWedge16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
/-- At a boundary point of a pure transverse tropical cell the one-sided
tangent cone still has full-dimensional open image. Its inequalities may
all be tight at the point; the direction toward the relative interior
satisfies EACH active one strictly. -/
theorem inward_patch (P:Tropical.Cell E) (N:E→L[ℝ]F) (pure:P.Pure (F:=F)) (good:P.Good N)
    {w:E} (hw:w∈P.carrier):∃U:Set F,IsOpen U∧U.Nonempty∧U⊆N '' {u|u∈P.S∧∀j,P.active w j→P.a j u≤0}:=by
  classical
  let g:=P.back N pure good
  let U:Set F:=⋂j,⋂ (_:P.active w j),{y:F|P.a j (g y)<0}
  refine ⟨U,?_,?_,?_⟩
  · apply isOpen_iInter_of_finite;intro i
    apply isOpen_iInter_of_finite;intro ih
    exact isOpen_lt ((P.a i).continuous.comp g.continuous) continuous_const
  · have norm:P.o-w∈P.S:=by simpa using P.S.neg_mem hw.1
    refine ⟨N (P.o-w),mem_iInter.mpr (fun i=>mem_iInter.mpr (fun hi=>?_))⟩
    change P.a i (P.back N pure good (N (P.o-w)))<0
    rw [P.back_forward N pure good norm,←neg_sub w P.o,map_neg]
    exact neg_neg_of_pos ((show P.a i (w-P.o)=P.b i from hi).symm ▸ P.pos i)
  · intro y hy;refine ⟨g y,⟨P.back_mem ..,fun i act=>?_⟩,P.forward_back ..⟩
    exact ((mem_iInter.mp (mem_iInter.mp hy i) act):P.a i (g y)<0).le
end EAC.ResultI.Phase15
end
