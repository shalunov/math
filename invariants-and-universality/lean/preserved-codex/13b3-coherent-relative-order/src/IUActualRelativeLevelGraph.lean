import IUActualRelativeBoundedHistory

/-! Read a level by existentially bounding the history inside the same X. -/
noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language
universe u
attribute [local instance] structureOnX

theorem levelTest : DP.{u} (I := Fin 2) (fun W v =>
    ∃ d : W.X, d.val.IsOrdinal ∧ boundedRead.{u}.Realize ![d,v 1,v 0]) := by
  let f : Fin 3 → Fin 2 ⊕ Fin 1 := ![.inr 0,.inl 1,.inl 0]
  have t : DP.{u} (I := Fin 2 ⊕ Fin 1) (fun W v =>
      boundedRead.{u}.Realize ![v (.inr 0),v (.inl 1),v (.inl 0)]) := by
    refine ⟨boundedRead.{u}.relabel f, fun W v => ?_⟩
    rw [Formula.realize_relabel]
    have e : v ∘ f = ![v (.inr 0),v (.inl 1),v (.inl 0)] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => rw [Fin.eq_zero i]; rfl
    rw [e]
  exact ((DP.ordinal (DF.var (.inr 0))).and t).ex

def levelFormula : language.Formula (Fin 2) := levelTest.{u}.choose

namespace World
variable (W : World.{u})

theorem rank_lt (x : W.X) (ho : x.val.IsOrdinal) : x.val.rank < W.κ.ord := by
  apply (W.H.toZFSet_mem_iff W.A).mp
  rw [ho.toZFSet_rank_eq]
  exact x.property

theorem readLevel (x : W.X) (ho : x.val.IsOrdinal) (y : W.X) :
    levelFormula.{u}.Realize ![y,x] ↔ y.val = W.level W.A x.val.rank := by
  refine (levelTest.{u}.choose_spec W ![y,x]).trans ?_
  change (∃ d : W.X, d.val.IsOrdinal ∧ boundedRead.{u}.Realize ![d,x,y]) ↔ _
  constructor
  · rintro ⟨d,od,t⟩
    have hd := W.rank_lt d od
    have ed : d = (⟨_,W.index_mem hd⟩ : W.X) := Subtype.ext od.toZFSet_rank_eq.symm
    rw [ed] at t
    obtain ⟨b,_,e,hy⟩ := (W.boundedRead_iff hd x y).mp t
    rw [e,Ordinal.rank_toZFSet]
    exact hy
  · intro hy
    have hd := W.below_succ (W.rank_lt x ho)
    exact ⟨⟨_,W.index_mem hd⟩,ZFSet.isOrdinal_toZFSet _,
      (W.boundedRead_iff hd x y).mpr ⟨_,Order.lt_succ _,ho.toZFSet_rank_eq.symm,hy⟩⟩

theorem levelGraph : LevelGraph W.level W.A W.X := ⟨levelFormula.{u},W.readLevel⟩

theorem firstStage :
    ∃ ψ : language.Formula (Fin 2), ∀ y : W.X, ∃ δ : Ordinal.{u},
      IsLeast {o | y.val ∈ W.level W.A o} δ ∧ δ.toZFSet ∈ W.X ∧ ∀ x : W.X,
      ψ.Realize ![x,y] ↔ x.val = δ.toZFSet :=
  W.levelGraph.first W.H (Cardinal.isSuccLimit_ord W.inc.aleph0_lt.le) rfl

theorem stageSymbols (F : Selectors W.A W.X) :
    Nonempty (@IndiscernibleTerms.Bank.StageSymbols skolemLanguage W.X W.A F.interpret W.level) :=
  F.stage_symbols W.H (Cardinal.isSuccLimit_ord W.inc.aleph0_lt.le) rfl W.levelGraph

end World
end IU.CardinalFoundation.Relative.Internal

namespace IU.CardinalFoundation.Relative
universe u

theorem LevelObservation.levelGraph
    {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} (H : LevelObservation level)
    {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord)
    {A : ZFSet.{u}} {γ : Ordinal.{u}} (hA : A ⊆ γ.toZFSet) (hγ : γ < κ.ord) :
    LevelGraph level A (level A κ.ord) :=
  (⟨level,A,κ,γ,H,hκ,good,hA,hγ⟩ : Internal.World).levelGraph

end IU.CardinalFoundation.Relative
