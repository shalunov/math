import IU11121RowsExactFusion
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

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

theorem often_tail (bc : BaseChange V W ι)
    {Φ N : W.obj} {seq : Iℕ V → W.obj}
    (cs : ∀ a, InternalTree.Condition W.toSets κ Φ N (seq a))
    (h : ∀ a b : Iℕ V, a ≤ b → Guarded W (seq b) (seq a) (ι a.val))
    (z : W.obj) (often : ∀ a, ∃ b, a ≤ b ∧ W.mem z (seq b)) :
    ∃ k : Iℕ V, ∀ a : Iℕ V, k ≤ a → W.mem z (seq a) := by
  obtain ⟨i,_,m⟩ := often 0
  obtain ⟨_,_,tr,_⟩ := cs i
  obtain ⟨_,mp⟩ := tr.1
  obtain ⟨s,ms,rfl⟩ := mp.1 _ m
  obtain ⟨_,_,k,n,g,P,c,_,cr,_⟩ := tr.2.2 _ ms
  obtain ⟨t,mt,rfl⟩ := bc.naturals cr.1
  let u : Iℕ V := ⟨t,mt⟩
  refine ⟨u+1,?_⟩
  intro a le
  obtain ⟨b,ab,hb⟩ := often a
  have ne : ¬ W.sub (ι a.val) (ι t) := by
    rw [bc.sub]
    exact fun e => (not_le.mpr (step_le.mp le)) (ProductSpace.N.sub.mpr e)
  obtain ⟨_,_,tb,_⟩ := cs b
  obtain ⟨_,mb⟩ := tb.1
  have atb : W.atPair (seq b) s (W.app (seq i) s) := hb
  have cb : InternalTree.Cell W.toSets (seq b) s k (ι t) g P := (map_at mb atb).trans c
  have eq := ((h a b ab).2 _ _ _ _ _ _ atb cb).resolve_right ne
  obtain ⟨v,sv⟩ := ((h a b ab).1 s ⟨_,atb⟩).1
  obtain ⟨_,_,ta,_⟩ := cs a
  obtain ⟨_,ma⟩ := ta.1
  rw [← map_at mb atb,eq]
  exact (ma.2 _ (pair_domain ma sv).1).2

theorem IterationRun.tail_of_often (run : IterationRun D₀ book f)
    (mi : V.mem i J) (present : RunDomain V f i)
    (gen : Generic (D₀.stages i).forcing G₀) (all : OnRun V f i G₀)
    {z : gen.Domain} (often : CellOften D₀ f i gen z) :
    CellTail D₀ f i gen z := by
  obtain ⟨α,start,step⟩ := run.2.2.2 i mi present
  obtain ⟨x,y,m⟩ := book.complete i mi
  let P := book.table.code i mi
  let W := extension P gen
  let seq := fun a : Iℕ V => gen.name (V.app (V.app f (α+a).val) i)
  obtain ⟨_,car,_⟩ := book.correct i mi x y m _ gen
  have cond (a : Iℕ V) : InternalTree.Condition W.toSets (Forcing.kind V.toSets Z i)
      (gen.name x) (gen.name y) (seq a) :=
    (car _).mp (run.on_carrier mi gen all _ (start a))
  obtain ⟨k,t⟩ := often_tail (ground_change P gen) cond (by
    intro a b ab
    obtain ⟨u,pu⟩ := prefix_exists V (V.app f (α+b).val) i
    exact (step x y m a b ab u pu _ gen (all _ _ pu)).choose_spec.2.2) z (by
    intro a
    obtain ⟨c,l,mc⟩ := often (α+a)
    obtain ⟨b,rfl⟩ := internal_gap ((le_add_of_nonneg_right (ProductSpace.N.nonneg a)).trans l)
    exact ⟨b,le_of_add_le_add_left l,mc⟩)
  refine ⟨α+k,?_⟩
  intro a le
  obtain ⟨b,rfl⟩ := internal_gap ((le_add_of_nonneg_right (ProductSpace.N.nonneg k)).trans le)
  exact t b (le_of_add_le_add_left le)

end
end IU11121.Spectra.FreshRows
