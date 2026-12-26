import IU844Double
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {w a b c d e i j z o n m D : M}
set_option maxHeartbeats 9600000

namespace FO
variable {α : Type} {x y z : (α → M) → M}
theorem succ (hx : TermD x) (hy : TermD y) :
    PredD (fun v => Succ (x v) (y v)) := by
  unfold Succ
  inside

theorem onto (hx : TermD x) (hy : TermD y) (hz : TermD z) :
    PredD (fun v => Onto (x v) (y v) (z v)) := by
  unfold Onto
  repeat' first | apply FO.maps | in_step

theorem equip (hx : TermD x) (hy : TermD y) :
    PredD (fun v => Equip (x v) (y v)) := by
  unfold Equip
  repeat' first | apply FO.onto | in_step

theorem add (hx : TermD x) (hy : TermD y) (hz : TermD z) :
    PredD (fun v => NAdd (x v) (y v) (z v)) := by
  unfold NAdd Union Disj
  repeat' first | apply FO.equip | in_step

theorem even (w : M) (hx : TermD x) : PredD (fun v => Even w (x v)) := by
  unfold Even
  repeat' first | apply FO.add | in_step
end FO

theorem DoubleRun.add (h : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (ai : App D i a) : NAdd i i a := by
  let P := fun x => ∀ y, App D x y → NAdd x x y
  have dP : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P
    repeat' first | apply FO.add | in_step
  refine zf.inductionOn hw P dP ?_ ?_ i (h.1.1.domain ai) a ai
  · intro x ex y app
    obtain rfl := h.1.1.unique (h.2.1 x ex) app
    refine ⟨x,x,fun l hl => absurd hl (ex l),fun l => ?_,emptyEquip ex ex,emptyEquip ex ex⟩
    exact ⟨Or.inl,fun e => e.elim id id⟩
  · intro x y hx s p v hv
    obtain ⟨u,hu⟩ := h.1.1.total hx
    obtain ⟨r,t,sr,st,ht⟩ := h.2.2 x y u hx s hu
    obtain rfl := h.1.1.unique hv ht
    exact (p u hu).nextTwo zf s sr st

theorem DoubleRun.even (h : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (a' : App D i a) : Even w a :=
  ⟨i,h.1.1.domain a',h.add zf hw a'⟩

theorem DoubleRun.strict (h : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (ai : App D i a) (bj : App D j b) (ij : i ∈ᵐ j) : a ∈ᵐ b := by
  let P := fun x => i ∈ᵐ x → ∀ y, App D x y → a ∈ᵐ y
  have hd : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P
    inside
  refine zf.inductionOn hw P hd (fun _ e hi => absurd hi (e i)) ?_ j
    (h.1.1.domain bj) ij b bj
  intro x y hx s p hy v hv
  obtain ⟨u,hu⟩ := h.1.1.total hx
  obtain ⟨r,t,sr,st,ht⟩ := h.2.2 x y u hx s hu
  obtain rfl := h.1.1.unique hv ht
  apply st.sub
  rcases (s i).1 hy with e|rfl
  · exact sr.sub a (p e u hu)
  · exact h.1.1.unique hu ai ▸ sr.mem

theorem DoubleRun.injective (h : DoubleRun w D) (zf : ZF M) (hw : Omega w) :
    InjectiveGraph D := by
  intro i j v ai bj
  rcases zf.trichotomy hw (h.1.1.domain ai) (h.1.1.domain bj) with t|t|t
  · exact absurd (h.strict zf hw ai bj t) (zf.not_mem_self _)
  · exact t
  · exact absurd (h.strict zf hw bj ai t) (zf.not_mem_self _)

theorem firstEven (zf : ZF M) (hw : Omega w) (ez : EmptySet z) : Even w z := by
  refine ⟨z,zf.zmem hw ez,z,z,fun i hi => absurd hi (ez i),fun i => ?_,
    emptyEquip ez ez,emptyEquip ez ez⟩
  exact ⟨Or.inl,fun e => e.elim id id⟩

theorem secondOdd (ez : EmptySet z) (so : Succ z o) : ¬ Even w o := by
  rintro ⟨x,_,a,b,dis,u,⟨f,hf,_⟩,⟨g,hg,_⟩⟩
  have single : ∀ k, k ∈ᵐ o → k = z := fun k hk =>
    ((so k).1 hk).elim (fun h => absurd h (ez _)) id
  have nx : InhabitedSet x := by
    rcases (u z).1 so.mem with h|h
    · obtain ⟨i,hi,_⟩ := hf.2 z h
      exact ⟨i,hi⟩
    · obtain ⟨i,hi,_⟩ := hg.2 z h
      exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := nx
  obtain ⟨j,hj⟩ := hf.1.1.total hi
  obtain ⟨k,hk⟩ := hg.1.1.total hi
  have ja := hf.1.2 i j hi hj
  have kb := hg.1.2 i k hi hk
  have ej := single j ((u j).2 (.inl ja))
  have ek := single k ((u k).2 (.inr kb))
  exact dis z (ej ▸ ja) (ek ▸ kb)

def Slot (D i k : M) : Prop := ∃ j, Succ i j ∧ App D j k

theorem DoubleRun.slot (h : DoubleRun w D) (hw : Omega w) (hi : i ∈ᵐ w) :
    ∃ k, Slot D i k := by
  obtain ⟨j,s,hj⟩ := hw.1.2 i hi
  obtain ⟨k,app⟩ := h.1.1.total hj
  exact ⟨k,j,s,app⟩

theorem DoubleRun.slotEq (h : DoubleRun w D) (zf : ZF M)
    (a' : Slot D i a) (b' : Slot D i b) : a = b := by
  obtain ⟨x,sx,hx⟩ := a'
  obtain ⟨y,sy,hy⟩ := b'
  obtain rfl := zf.succUnique sx sy
  exact h.1.1.unique hx hy

theorem DoubleRun.slotInj (h : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (a' : Slot D i a) (b' : Slot D j a) : i = j := by
  obtain ⟨x,sx,hx⟩ := a'
  obtain ⟨y,sy,hy⟩ := b'
  obtain rfl := h.injective zf hw _ _ _ hx hy
  exact zf.succInject sx sy

theorem DoubleRun.later (h : DoubleRun w D) (zf : ZF M) (hw : Omega w) (ez : EmptySet z)
    (slot : Slot D i a) : z ∈ᵐ a := by
  obtain ⟨x,s,hx⟩ := slot
  refine h.strict zf hw (h.2.1 z ez) hx ?_
  exact (s z).2 (zf.zeroBelow hw ez (zf.natSub hw (h.1.1.domain hx) i s.mem))

end IU844
