import IU11121RowsTailCell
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

theorem IterationRun.eventual_coordinate (run : IterationRun D₀ book f)
    (mi : V.mem i J) (present : RunDomain V f i)
    (gen : Generic (D₀.stages i).forcing G₀) (all : OnRun V f i G₀) :
    ∃ q, gen.mem q (gen.name (D₀.stages i).carrier) ∧
      ∀ z, gen.mem z q → CellTail D₀ f i gen z := by
  obtain ⟨X,mf⟩ := run.1
  obtain ⟨α,start,step⟩ := run.2.2.2 i mi present
  obtain ⟨x,y,m⟩ := book.complete i mi
  let P := book.table.code i mi
  let W := extension P gen
  let kind := Forcing.kind V.toSets Z i
  let seq := fun a : Iℕ V => gen.name (V.app (V.app f (α+a).val) i)
  have sp (n : Iℕ V) : Supported V J (V.app f n.val) := (run.2.1 n).1.1
  obtain ⟨h,mh,ev⟩ := delayed_sequence mf α start
    (fun n => (run.2.1 n).2 i) sp
  obtain ⟨sc,car,_⟩ := book.correct i mi x y m _ gen
  obtain ⟨q,cq,lower⟩ := aligned_names P gen (κ:=kind)
    (car:=gen.name (D₀.stages i).carrier) sc mh (by
      intro a b ab
      obtain ⟨u,pu⟩ := prefix_exists V (V.app f (α+b).val) i
      rw [ev a,ev b]
      exact step x y m a b ab u pu _ gen (all _ _ pu))
  refine ⟨q,(car _).mpr cq,?_⟩
  intro z mz
  have cond (a : Iℕ V) : InternalTree.Condition W.toSets kind (gen.name x) (gen.name y)
      (seq a) := (car _).mp (run.on_carrier mi gen all _ (start a))
  have guard (a : Iℕ V) : Guarded W q (seq a) (check P gen a.val) := by
    have b := lower a
    rw [ev a] at b
    exact b
  obtain ⟨k,h⟩ := guarded_eventual (ground_change P gen) cq cond guard z mz
  refine ⟨α+k,?_⟩
  intro a le
  obtain ⟨b,rfl⟩ := internal_gap ((le_add_of_nonneg_right (ProductSpace.N.nonneg k)).trans le)
  exact h b (le_of_add_le_add_left le)

theorem IterationRun.frequently_below (run : IterationRun D₀ book f)
    (mi : V.mem i J) (gen : Generic (D₀.stages i).forcing G₀) (all : OnRun V f i G₀)
    {q : gen.Domain} (mq : gen.mem q (gen.name (D₀.stages i).carrier))
    (often : ∀ z, gen.mem z q → CellOften D₀ f i gen z)
    (a : Iℕ V) (da : Dom V.toSets (V.app f a.val) i) :
    HasEdge gen.mem (gen.name (D₀.stages i).relation) q (gen.name (V.app (V.app f a.val) i)) := by
  obtain ⟨x,y,m⟩ := book.complete i mi
  obtain ⟨_,car,ed⟩ := book.correct i mi x y m _ gen
  let W := extension (book.table.code i mi) gen
  apply (edge_equiv W _ _ _).mpr
  apply (ed _ _).mpr
  have cq := (car _).mp mq
  refine ⟨cq,(car _).mp (run.on_carrier mi gen all a da),refines_by_cells cq ?_⟩
  intro z mz
  obtain ⟨b,le,h⟩ := often z mz a
  have l := (ed _ _).mp ((edge_equiv W _ _ _).mp (run.on_edge mi gen all le da))
  exact ⟨_,l.1,h,l.2.2⟩

end
end IU11121.Spectra.FreshRows
