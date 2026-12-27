import IU611MartinTapes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- Turn an actual tape in the hierarchy back into the graph on ω.
Every point of Cantor space is present in the local universes on a cone. -/

variable {u : M.obj}

theorem fromTape (ht : M.isTrans t) (hx : M.Map x M.omega M.two)
    (h : Inner M t (real M x).v) : Inner M t x := by
  let j := inc ht
  let N := model ht
  haveI : ZF N := modelZF ht
  let v : N.obj := ⟨_,h⟩
  let R := fun i y => (N.mem i v ∧ y = N.one) ∨ (¬ N.mem i v ∧ y = N.empty)
  have d : DefRel N R := by apply D.binary;unfold R;repeat' foStep
  have ex (i) (_ : N.mem i N.omega) : ∃ y, N.mem y N.two ∧ R i y := by
    by_cases k : N.mem i v
    · exact ⟨_,succMem.mpr (.inr rfl),.inl ⟨k,rfl⟩⟩
    exact ⟨_,succMem.mpr (.inl (succMem.mpr (.inr rfl))),.inr ⟨k,rfl⟩⟩
  have un (i) (_ : N.mem i N.omega) (y w) (_ : N.mem y N.two) (_ : N.mem w N.two)
      (l : R i y) (k : R i w) : y = w := by
    rcases l with ⟨l,rfl⟩|⟨l,rfl⟩ <;> rcases k with ⟨k,rfl⟩|⟨k,rfl⟩
    · rfl
    · exact (k l).elim
    · exact (l k).elim
    rfl
  obtain ⟨y,my,e⟩ := makeGraph d ex un
  have m : M.Map (j.up y) M.omega M.two := j.mapUp my
  have a : Baire M x := ⟨hx.1,fun i hi => ⟨twoSub M _ (hx.2 i hi).1,(hx.2 i hi).2⟩⟩
  have g := graphOfMap a
  have bit (i) (hi : M.mem i M.omega) : M.mem i (real M x).v ↔ M.app x i ≠ M.empty := by
    let n : Num M := ⟨i,hi⟩
    have inner : IU823FO.Inside (IU823FO.val (machine M) x) := ⟨x,g⟩
    refine (inner.spec.2 n).trans ?_
    change _ ↔ M.app x n.v ≠ M.empty
    rw [graphApp g n]
    exact not_congr ⟨fun w => congrArg IU823FO.N.v w,fun w =>
      IU823FO.N.ext (show _ = (0 : Num M).v from w)⟩
  have eq : j.up y = x := by
    apply streamEq m hx
    intro i hi
    rw [getMap m hi,getMap hx hi]
    let i' : N.obj := ⟨_,innerOrdinal ht (natOrdinal hi)⟩
    have h' : N.mem i' N.omega := hi
    change M.app (j.up y) (j.up i') = _
    rw [j.evaluate (graph my) h']
    rcases e _ h' with ⟨l,hv⟩|⟨l,hv⟩
    · rw [hv]
      exact ((bitCases (hx.2 _ hi).1).resolve_left ((bit _ hi).mp l)).symm
    rw [hv]
    exact (Classical.byContradiction fun n => l ((bit _ hi).mpr n) : M.app x i = M.empty).symm
  exact eq ▸ (show Inner M t (j.up y) from y.property)

def Present (M : Sets.{u}) [ZF M] (u x i : M.obj) :=
  ∀ t, Seed M u i t → Inner M t x

theorem present (hc : Cantor M c) (hx : M.mem x c) (u : M.obj) :
    Large M (Present M u x) :=
  ⟨real M x,fun _ l _ s => fromTape s.2.1 ((hc _).mp hx) (lowerTape l s)⟩

end IU611.Martin
