import IU4102CrossLimitKernel
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def CrossSuccessorCode (w C' i B x y : V) : Prop :=
  RankedRoster w C' i y ∧ WordTranslation B x y

def crossSuccessorCodeF (w C' i B x y : Nat) : F :=
  both (rankedRosterF w C' i y) (wordTranslationF B x y)

theorem crossSuccessorCodeS (s : Nat → V) (w C' i B x y : Nat) :
    sat (crossSuccessorCodeF w C' i B x y) s ↔
      CrossSuccessorCode (s w) (s C') (s i) (s B) (s x) (s y) := by
  simp only [crossSuccessorCodeF,CrossSuccessorCode,andS,rankedRosterS,wordTranslationS]

/-- The same actual successor constructor in both towers, composed
with the single earlier-rank comparison map. Slot enumerations
can have repetitions, and equality is mutual hit, not pointwise. -/
theorem actualCrossSuccessorCode (H : ZF V)
    {w a L C E Q L' C' E' Q' i r B x : V}
    (old : tower w a L C E Q) (new : tower w a L' C' E' Q')
    (ia : le i a) (si : succ r i) (gB : graph B (row C r) (row C' r))
    (cx : row C i x) :
    ∃ y, row C' i y ∧ ∀ y', CrossSuccessorCode w C' r B x y' ↔ y' = y := by
  have gx := (successorDiagramRow H old ia si x).mp cx
  obtain ⟨y,gy,ey⟩ := chain H gx gB
  exact ⟨y,(successorDiagramRow H new ia si y).mpr gy,fun y' =>
    ⟨fun ⟨g',e'⟩ => graphValUnique H g' gy (fun k v => (e' k v).trans (ey k v).symm),
      fun e => e.symm ▸ ⟨gy,ey⟩⟩⟩

theorem crossSuccessorHit
    {w C C' E E' B r x y x' y' : V}
    (gX : RankedRoster w C r x) (gY : RankedRoster w C r y) 
    (gB : graph B (row C r) (row C' r))
    (be : ∀ u v x y, val B u x → val B v y → (rel E' r x y ↔ rel E r u v))
    (hx : CrossSuccessorCode w C' r B x x') (hy : CrossSuccessorCode w C' r B y y') :
    hit E' r x' y' ↔ hit E r x y := by
  constructor
  · intro h k u ku
    obtain ⟨u',bu⟩ := total gB (typed gX ku).2
    have ku' := (hx.2 k u').mpr ⟨u,ku,bu⟩
    obtain ⟨l,v',lv',uv'⟩ := h k u' ku'
    obtain ⟨v,lv,bv⟩ := (hy.2 l v').mp lv'
    exact ⟨l,v,lv,(be u v u' v' bu bv).mp uv'⟩
  · intro h k u' ku'
    obtain ⟨u,ku,bu⟩ := (hx.2 k u').mp ku'
    obtain ⟨l,v,lv,uv⟩ := h k u ku
    obtain ⟨v',bv⟩ := total gB (typed gY lv).2
    exact ⟨l,v',(hy.2 l v').mpr ⟨v,lv,bv⟩,(be u v u' v' bu bv).mpr uv⟩

theorem actualCrossSuccessorKernel (H : ZF V)
    {w a L C E Q L' C' E' Q' i r B x y x' y' : V}
    (old : tower w a L C E Q) (new : tower w a L' C' E' Q')
    (ia : le i a) (si : succ r i) (gB : graph B (row C r) (row C' r))
    (be : ∀ u v x y, val B u x → val B v y → (rel E' r x y ↔ rel E r u v))
    (cx : row C i x) (cy : row C i y)
    (hx : CrossSuccessorCode w C' r B x x') (hy : CrossSuccessorCode w C' r B y y') :
    rel E' i x' y' ↔ rel E i x y := by
  have gx := (successorDiagramRow H old ia si x).mp cx
  have gy := (successorDiagramRow H old ia si y).mp cy
  exact (successorRosterKernel H new ia si hx.1 hy.1).trans
    ((and_congr (crossSuccessorHit gx gy gB be hx hy) (crossSuccessorHit gy gx gB be hy hx)).trans
     (successorRosterKernel H old ia si gx gy).symm)

end IU4102.Native
