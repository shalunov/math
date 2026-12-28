import IU11121RowsSecondCardinal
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

structure PrefixWindow (d : MeasuredIteration V Z J) (book : ScaleBook d)
    (i : V.obj) (mi : V.mem i J) (P : Presentation (d.stages i).forcing) where
  it : MeasuredIteration V Z i
  table : ScaleBook it
  sameC : table.conditions = book.conditions
  sameE : table.edges = book.edges
  carrier : it.presentation.carrier = P.carrier
  edges : it.presentation.edges = P.edges

theorem window_at [Countable V.obj] (d : MeasuredIteration V Z J)
    (book : ScaleBook d) (mi : V.mem i J) (P : Presentation (d.stages i).forcing) :
    Nonempty (PrefixWindow d book i mi P) := by
  obtain ⟨H,B,c,e,a,b,row⟩ := d.run.records _ mi
  obtain ⟨f,pf⟩ := prefix_exists V d.history i
  have run : MeasureHistory V d.randomFormula d.starFormula Z i f := History.shorten d.run d.ord mi pf
  have read : ReadsHistory V i f d.stages := by
    intro j mj
    obtain ⟨Q,l⟩ := d.read _ (d.ord.1 _ mi _ mj)
    exact ⟨Q,fun _ _ _ _ _ _ h => l _ _ _ _ _ _ ((prefix_at pf).mp h).1⟩
  have same := d.coherent mi row
  let Q : Presentation (V:=V) (smallSegment V d.stages i B) :=
    ⟨P.carrier,P.edges,fun p => (P.valid p).trans (same.1 p),
      fun p q => (P.edge p q).trans (same.2 p q)⟩
  let it : MeasuredIteration V Z i :=
    ⟨ord_mem d.ord mi,d.randomFormula,d.starFormula,d.random,d.star,f,run,d.stages,read,
      fun _ m => d.starts _ (d.ord.1 _ mi _ m),fun _ m => d.meanings _ (d.ord.1 _ mi _ m),
      H,B,(d.run.read mi pf row).1,Q⟩
  let tab : StageTable V it.stages i book.conditions book.edges book.carriers book.relations :=
    ⟨fun _ m => book.table.code _ (d.ord.1 _ mi _ m),
      fun _ m => book.table.conditions _ (d.ord.1 _ mi _ m),
      fun _ m => book.table.edges _ (d.ord.1 _ mi _ m),
      fun _ m => book.table.carrier _ (d.ord.1 _ mi _ m),
      fun _ m => book.table.relation _ (d.ord.1 _ mi _ m)⟩
  obtain ⟨s,ps⟩ := prefix_exists V book.scales i
  have ms := (prefix_map ps book.mapped (d.ord.1 _ mi)).1
  let bk : ScaleBook it :=
    ⟨book.conditions,book.edges,book.carriers,book.relations,tab,s,book.bound,ms,
      fun j m => by
        obtain ⟨x,y,l⟩ := book.complete j (d.ord.1 _ mi _ m)
        exact ⟨x,y,(prefix_at ps).mpr ⟨l,m⟩⟩,
      fun j m x y k => book.correct j (d.ord.1 _ mi _ m) x y ((prefix_at ps).mp k).1⟩
  exact ⟨it,bk,rfl,rfl,rfl,rfl⟩

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

theorem PrefixWindow.valid (w : PrefixWindow D₀ book i mi Q₀) (p : V.obj) :
    w.it.order.valid p ↔ (D₀.stages i).forcing.valid p := by
  rw [← w.it.presentation.valid,w.carrier,Q₀.valid]

theorem PrefixWindow.refines (w : PrefixWindow D₀ book i mi Q₀) (p q : V.obj) :
    Forcing.Refines w.it.order p q ↔ Forcing.Refines (D₀.stages i).forcing p q := by
  rw [← w.it.presentation.edge,w.edges,Q₀.edge]

end
end IU11121.Spectra.FreshRows
