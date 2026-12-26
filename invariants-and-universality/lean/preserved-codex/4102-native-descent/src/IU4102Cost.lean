import IU4102RawQuotient
import IU4101Interval
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def costF (Q a θ R U d : Nat) : F :=
  ex (ex (both (admF (Q+2) (a+2) (θ+2) (R+2) 1)
    (both (supF 1 (U+2) 0) (tailF 0 (a+2) (d+2)))))

theorem costS (s : Nat → V) (Q a θ R U d : Nat) :
    sat (costF Q a θ R U d) s ↔ cost (s Q) (s a) (s θ) (s R) (s U) (s d) := by
  simp only [costF,cost,exS,andS,admS,supS,tailS,push]

theorem costLe {Q a θ R U d : V} (H : ZF V) (ha : ord a)
    (c : cost Q a θ R U d) : le d a := by
  obtain ⟨u,_,_,_,td⟩ := c
  obtain ⟨e,he⟩ := sep H a (fun _ => ¬ True) (.imp (.imp .bot .bot) .bot)
    (fun _ => a) (by
      intro
      exact ⟨fun f _ => f id,fun f _ => f trivial⟩)
  have emp : void e := by
    intro x hx
    exact ((he x).mp hx).2 trivial
  have t0 : tail e a a := baseTail H emp a ha
  exact tailAntitone H (fun i hi => (emp i hi).elim) td t0

/-- For a *fixed* U, use actual separation of the ordinal-valued cost
set and Foundation; this needs no countability of the constraints or
of exceptional targets, unlike simultaneous attainment. -/
theorem leastFixedCost (H : ZF V) {Q a θ R U : V} (ha : ord a)
    (nonempty : ∃ d, cost Q a θ R U d) :
    ∃ d, cost Q a θ R U d ∧ ∀ e, cost Q a θ R U e → le d e := by
  obtain ⟨A,hA⟩ := adjunction H a a
  obtain ⟨B,hB⟩ := sep H A (cost Q a θ R U) (costF 1 2 3 4 5 0)
    (push Q (push a (push θ (push R fun _ => U)))) (by intro; simp only [costS,push])
  have spec (i : V) : i ∈ B ↔ cost Q a θ R U i :=
    (hB i).trans (and_iff_right_of_imp fun h => (hA i).mpr (costLe H ha h))
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨d,hd,min'⟩ := H.2.1 B (fun e => e i ((spec i).mpr hi))
  have hd' := (spec d).mp hd
  have od : ord d := by obtain ⟨_,_,_,_,t⟩ := hd'; exact t.1
  refine ⟨d,hd',?_⟩
  intro e he
  have oe : ord e := by obtain ⟨_,_,_,_,t⟩ := he; exact t.1
  exact (compareOrd H od oe).elim id (fun h => (min' e h ((spec e).mpr he)).elim)

theorem zeroAdmissible (H : ZF V) {w a L C E Q θ R : V} (hw : omega w)
    (ha : ord a) (t : tower w a L C E Q) (hr : rules R θ) :
    ∃ j, adm Q a θ R j := by
  obtain ⟨z,_,hz⟩ := hw.1.1
  have oz : ord z := ⟨fun i hi => (hz i hi).elim,fun i hi => (hz i hi).elim⟩
  have za : le z a := by
    by_cases h : void a
    · exact .inr (ext H fun x => ⟨fun hx => (hz x hx).elim,fun hx => (h x hx).elim⟩)
    · exact .inl (emptyBelow H hz ha h)
  obtain ⟨j,gj,ej⟩ := constantGraph (A := el θ) (B := fun x => le x a) H ⟨θ,fun _ => Iff.rfl⟩ (c := z) za
  refine ⟨j,gj,?_⟩
  intro p S T Z hp h
  obtain ⟨_,_,nonempty⟩ := ruleData hr hp h
  have jz (U : V) : sup j U z := by
    intro x
    exact ⟨fun hx => (hz x hx).elim,fun ⟨i,v,_,iv,xv⟩ =>
      (hz x (((ej i v).mp iv).2 ▸ xv)).elim⟩
  obtain ⟨y,hy⟩ := Classical.byContradiction
    (fun k : ¬ ∃ y, y ∈ Z => nonempty fun v hv => k ⟨v,hv⟩)
  have rz := zeroRow H t za hz
  exact ⟨z,z,z,jz S,jz T,baseTail H hz z oz,
    singletonEmb H (fun v hv => (rz v).mp hv) ((rz z).mpr rfl) hy⟩

theorem fixedCostExists (H : ZF V) {w a L C E Q θ R U : V} (hw : omega w)
    (ha : ord a) (t : tower w a L C E Q) (hr : rules R θ) :
    ∃ d, cost Q a θ R U d ∧ ∀ e, cost Q a θ R U e → le d e := by
  apply leastFixedCost H ha
  obtain ⟨j,hj⟩ := zeroAdmissible H hw ha t hr
  obtain ⟨u,hu,_⟩ := supExists (S := U) H ha hj.1
  obtain ⟨d,hd⟩ := tailExists H u ha
  exact ⟨d,j,u,hj,hu,hd⟩

end IU4102.Native
