import IUActualSurvivalCriterion
import IUActualAllSetSharp

/-! A single parameter-free membership test for a candidate diagram.
No class, interpretation, proposed isomorphism or forcing predicate
is available to the test. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
namespace Ambient
open FirstOrder FirstOrder.Language Relative Inside CutTemplate Mark IUActualGroundForcing
open scoped Ordinal
universe u

variable {I J : Type}
attribute [local instance] structureOnX

set_option maxHeartbeats 1600000

def Check (W : World.{u}) (x s : W.X) (w : Val (Fin 14) W) :=
  let C := ClassOf 0 1 2 3 W w
  (w 3).val.IsOrdinal ∧ (w 5).val.IsOrdinal ∧ (w 4).val ⊆ (w 5).val ∧
    (w 5).val ∈ (w 6).val ∧ x.val ∈ (w 9).val ∧
    Stage W (w 4) (w 6) (w 9) ∧ Stage W (w 4) (w 7) (w 10) ∧
    Stage W x (w 6) (w 11) ∧ Stage W x (w 7) (w 12) ∧
    Blocks W.X W.θ C ∧ Points W.θ (w 4).val C ∧ Points W.θ x.val C ∧
    Reps C (w 6).val (w 7).val (w 8).val ∧
    (w 13).val = Silver.DiagramSet (w 4).val (w 9).val (w 8).val (w 10).val ∧
    s.val = Silver.DiagramSet x.val (w 11).val (w 8).val (w 12).val

theorem DP.candidate :
    DP.{u} (I := Fin 2) (fun W v => ∃ w, Check W (v 0) (v 1) w) := by
  let J := Fin 2 ⊕ Fin 14
  let x : J := .inl 0
  let s : J := .inl 1
  let a : Fin 14 → J := Sum.inr
  let C := ClassOf.{u} (a 0) (a 1) (a 2) (a 3)
  have sup : ∀ W v z, C W v z → ∃ j < W.θ, z = j.toZFSet := fun _ _ _ h => h.1
  have h : ClassTest C := @class_test.{u} J (a 0) (a 1) (a 2) (a 3)
  have t (i) := DF.var.{u} (a i)
  have predicates := (DP.blocks (C := C) @h).and ((DP.points (C := C) (a 4) @h sup).and
    ((DP.points (C := C) x @h sup).and ((DP.reps (C := C) (a 6) (a 7) (a 8) @h).and
      ((DP.diagram (a 4) (a 9) (a 8) (a 10) (a 13)).and (DP.diagram x (a 11) (a 8) (a 12) s)))))
  have stages := (stage (a 4) (a 6) (a 9)).and ((stage (a 4) (a 7) (a 10)).and
    ((stage x (a 6) (a 11)).and ((stage x (a 7) (a 12)).and predicates)))
  exact ((ordinal (t 3)).and ((ordinal (t 5)).and ((subset (a 4) (a 5)).and
    (((t 5).mem (t 6)).and (((DF.var x).mem (t 9)).and stages))))).exs

theorem World.check_iff (W : World.{u}) (x s : W.X) :
    (∃ w, Check W x s w) ↔ Candidate W.X W.θ x.val s.val := by
  constructor
  · rintro ⟨w,t,d,sub,dc,early,⟨c,hc,ec,l⟩,⟨b,hb,eb,r⟩,⟨i,_,ei,u⟩,⟨j,_,ej,v⟩,
      bl,p,q,reps,f,g⟩
    obtain ⟨δ,hδ,ed⟩ := (W.ordinal_iff _).mp d
    obtain ⟨a,ha,ea⟩ := (W.ordinal_iff _).mp t
    obtain rfl := Ordinal.toZFSet_injective (ec.symm.trans ei)
    obtain rfl := Ordinal.toZFSet_injective (eb.symm.trans ej)
    rw [ed] at sub
    rw [ed,ec,Ordinal.toZFSet_mem_toZFSet_iff] at dc
    rw [l] at early
    rw [ec,eb] at reps
    rw [l,r] at f
    rw [u,v] at g
    let C := ClassOf 0 1 2 3 W w
    let base : Seed W.X W.θ x.val :=
      ⟨_,δ,C,(w 4).prop,hδ,sub,observed.monotone _ hc.le early,W.stages _,p,bl⟩
    refine ⟨⟨base,c,b,_,dc,early,reps,(w 8).prop,q,W.stages x,?_,s.prop,g⟩,?_⟩
    · exact f ▸ (w 13).prop
    · exact ⟨_,(w 0).prop,_,(w 1).prop,_,(w 2).prop,a,ha,by rw [←ea]; rfl⟩
  · rintro ⟨p,D,hD,K,hK,f,hf,t,ht,h⟩
    have hc := p.good.lt p.reps.1
    have hb := p.good.lt p.reps.2.1
    let w : Val (Fin 14) W :=
      ![⟨D,hD⟩,⟨K,hK⟩,⟨f,hf⟩,⟨_,W.index_mem ht⟩,⟨_,p.code⟩,⟨_,W.index_mem p.small⟩,
        ⟨_,W.index_mem hc⟩,⟨_,W.index_mem hb⟩,⟨_,p.inModel⟩,⟨_,p.stages p.c hc⟩,
        ⟨_,p.stages p.b hb⟩,⟨_,p.cuts p.c hc⟩,⟨_,p.cuts p.b hb⟩,⟨_,p.companion⟩]
    change p.C = ClassOf 0 1 2 3 W w at h
    refine ⟨w, ZFSet.isOrdinal_toZFSet _, ZFSet.isOrdinal_toZFSet _,p.sub,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr p.low,p.early,⟨_,hc,rfl,rfl⟩,⟨_,hb,rfl,rfl⟩,
      ⟨_,hc,rfl,rfl⟩,⟨_,hb,rfl,rfl⟩,?_,?_,?_,?_,rfl,p.signed⟩
    · exact h ▸ p.blocks
    · exact h ▸ p.good
    · exact h ▸ p.decoded
    · exact h ▸ p.reps

end Ambient

open FirstOrder FirstOrder.Language
open Silver (membership memberStructure eraseAux eraseAux_iff)
universe v

/-- The two slots are the parameter and the proposed signed diagram. -/
def sharpFormula : membership.Formula (Fin 2) :=
  eraseAux (Ambient.DP.candidate.{v}).choose

theorem sharpFormula_iff (W : Ambient.World.{v}) (x s : W.X) :
    @Formula.Realize membership _ (memberStructure W.X) _ sharpFormula.{v} ![x,s] ↔
      Candidate W.X W.θ x.val s.val :=
  (eraseAux_iff W.X (Ambient.DP.candidate.{v}).choose ![x,s] default).trans
    (((Ambient.DP.candidate.{v}).choose_spec W ![x,s]).trans (W.check_iff x s))

/-- The identical pure membership sentence is used before and after forcing. -/
def everySetHasASharp : membership.Sentence :=
  let slots : Fin 2 → (Empty ⊕ Fin 1) ⊕ Fin 1 := ![.inl (.inr 0),.inr 0]
  ((sharpFormula.{v}.relabel slots).iExs (Fin 1)).iAlls (Fin 1)

def Satisfies (X : ZFSet.{v}) :=
  @Sentence.Realize membership X (memberStructure X) everySetHasASharp.{v}

theorem sentence_iff (W : Ambient.World.{v}) :
    Satisfies W.X ↔ EverySet W.X W.θ := by
  let := memberStructure W.X
  let r : Fin 2 → (Empty ⊕ Fin 1) ⊕ Fin 1 := ![.inl (.inr 0),.inr 0]
  have eq (x s : Fin 1 → ↥W.X) :
      Sum.elim (Sum.elim (default : Empty → ↥W.X) x) s ∘ r = ![x 0,s 0] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rw [Fin.eq_zero j]; rfl
  simp only [Satisfies,Sentence.Realize,everySetHasASharp,Formula.realize_iAlls,
    Formula.realize_iExs,Formula.realize_relabel]
  change (∀ x : Fin 1 → ↥W.X, ∃ s : Fin 1 → ↥W.X, sharpFormula.{v}.Realize
    (Sum.elim (Sum.elim (default : Empty → ↥W.X) x) s ∘ r)) ↔ _
  simp only [eq,sharpFormula_iff W]
  constructor
  · intro h x hx
    obtain ⟨s,t⟩ := h ![⟨x,hx⟩]
    exact ⟨_,t⟩
  · intro h x
    obtain ⟨s,p,t⟩ := h _ (x 0).prop
    exact ⟨![⟨s,p.internal⟩],p,t⟩

end IU.CardinalFoundation.Survival
