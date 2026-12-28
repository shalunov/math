import IU11121RowsRunCompatibility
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

def TraceOn (d : MeasuredIteration V Z J) (book : ScaleBook d) (R g K U : V.obj) :=
  ∀ i, V.mem i K → RunDomain V g i → ∃ b : Iℕ V,
    ∀ a : Iℕ V, b ≤ a → ∀ x, QueryAt V R (V.succ a.val) x →
      ∀ (mi : V.mem i J) G (gen : Generic (d.stages i).forcing G), OnRun V g i G →
      (gen.mem (check (book.table.code i mi) gen x) (gen.name (V.app (V.app g a.val) i)) ↔
      ∃ t y, t ∈ G ∧ V.atPair U i (V.ordered a.val y) ∧ Shows d book t y)

theorem CellClock.after (clock : CellClock V A f) (mx : V.mem x A) (b : Iℕ V) :
    ∃ a : Iℕ V, b ≤ a ∧ QueryAt V f (V.succ a.val) x := by
  obtain ⟨j,lt,m⟩ := clock.late mx b
  obtain ⟨u,e⟩ := internal_gap (step_le.mpr lt)
  have h : j = (b+u)+1 := e.trans (by ring)
  rw [h,next_val] at m
  exact ⟨b+u,le_add_of_nonneg_right (ProductSpace.N.nonneg u),m⟩

theorem IterationRun.old_entry (run : IterationRun D₀ book g)
    (clock : CellClock V A R) (mi : V.mem i J) (present : RunDomain V g i)
    (gen : Generic (D₀.stages i).forcing G₀) (along : OnRun V g i G₀)
    {z : gen.Domain} (m : CellTail D₀ g i gen z) :
    ∃ x, V.mem x A ∧ check (book.table.code i mi) gen x = z := by
  obtain ⟨a,d⟩ := present
  obtain ⟨b,t⟩ := m
  obtain ⟨x,y,xy⟩ := book.complete i mi
  obtain ⟨sc,car,_⟩ := book.correct i mi x y xy _ gen
  have mem := run.on_carrier mi gen along (max a b)
    ((run.2.2.1 a _ (le_max_left _ _)).2.2.1 _ d)
  have bc := ground_change (book.table.code i mi) gen
  let v := gen.name (V.app (V.app g (max a b).val) i)
  have cp := (car v).mp mem
  exact (bc.members A z).mp (clock.1.2 _ _ bc _ _ _ v sc cp z (t (max a b) (le_max_right _ _)))

theorem traces_agree (first : IterationRun D₀ book f) (clock : CellClock V A R)
    (l : TraceOn D₀ book R f K U) (r : TraceOn D₀ book R g K U)
    (both : ∀ i, RunDomain V f i → RunDomain V g i → V.mem i K) :
    CellAgreement D₀ f g := by
  intro i mi df dg G gen a b z m
  have mk := both i df dg
  obtain ⟨n,left⟩ := l i mk df
  obtain ⟨p,right⟩ := r i mk dg
  obtain ⟨x,mx,rfl⟩ := first.old_entry clock mi df gen a m
  obtain ⟨j,t⟩ := m
  intro k
  obtain ⟨s,le,key⟩ := clock.after mx (max (max n p) (max j k))
  obtain ⟨np,jk⟩ := max_le_iff.mp le
  obtain ⟨ns,ps⟩ := max_le_iff.mp np
  obtain ⟨js,ks⟩ := max_le_iff.mp jk
  exact ⟨s,ks,(right s ps x key mi G gen b).mpr ((left s ns x key mi G gen a).mp (t s js))⟩

end
end IU11121.Spectra.FreshRows
