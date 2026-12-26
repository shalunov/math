import DropRows

open Function Set Filter Topology
namespace IU355
def H : Set W := {z | ∀ i j, (z i).1 = (z j).1 → J1.r (z i).2 (z j).2}

theorem residual_H : H ∈ residual W := by
  refine eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun j => ?_
  rcases eq_or_ne i j with rfl | ne
  · exact Eventually.of_forall fun _ _ => rfl
  · exact (separate i j ne).mono fun _ a e => (a e).elim

theorem transfer {z w : W} (h : z ∈ H) (f : ∀ i, ∃ j, F.r (w i) (z j)) : w ∈ H := by
  intro i j eq
  obtain ⟨k,a,b⟩ := f i
  obtain ⟨l,c,d⟩ := f j
  exact J1.trans b (J1.trans (h k l (a.symm.trans (eq.trans c))) (J1.symm d))

def pack (a b : C) : C := fun n =>
  if (Nat.unpair n).1 = 0 then a (Nat.unpair n).2 else b (Nat.unpair n).2

theorem pack_eq {a b c d : C} (h : pack a b = pack c d) : a = c ∧ b = d :=
  ⟨funext fun i => by simpa [pack] using congrFun h (Nat.pair 0 i),
   funext fun i => by simpa [pack] using congrFun h (Nat.pair 1 i)⟩

def flat (z : W) : X := fun n =>
  pack (z (Nat.unpair n).1).1 ((z (Nat.unpair n).1).2 (Nat.unpair n).2)

theorem flat_cont : Continuous flat := by
  refine continuous_pi fun n => continuous_pi fun k => ?_
  simp only [flat,pack]
  split
  · exact (continuous_apply _).comp (continuous_apply _).fst
  · exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply _).snd)

theorem flat_range (z : W) (t u : C) :
    pack t u ∈ range (flat z) ↔ ∃ i, t = (z i).1 ∧ u ∈ range (z i).2 := by
  constructor
  · rintro ⟨n,e⟩
    obtain ⟨a,b⟩ := pack_eq e
    exact ⟨_,a.symm,_,b⟩
  · rintro ⟨i,rfl,k,rfl⟩
    exact ⟨Nat.pair i k,by simp [flat]⟩

theorem flat_incl {z w : W} (f : ∀ i, ∃ j, F.r (z i) (w j)) :
    range (flat z) ⊆ range (flat w) := by
  rintro _ ⟨n,rfl⟩
  obtain ⟨j,a,b⟩ := f (Nat.unpair n).1
  exact (flat_range w _ _).mpr ⟨j,a,(show range _ = range _ from b) ▸ mem_range_self _⟩

theorem recover_row {z w : W} (h : w ∈ H) (e : range (flat z) ⊆ range (flat w))
    {i j} (a : (z i).1 = (w j).1) : range (z i).2 ⊆ range (w j).2 := by
  intro u hu
  obtain ⟨k,b,v⟩ := (flat_range w _ _).mp (e ((flat_range z _ _).mpr ⟨i,rfl,hu⟩))
  exact (show range (w k).2 = range (w j).2 from h k j (b.symm.trans a)) ▸ v

theorem flat_reflect {z w : W} (hz : z ∈ H) (hw : w ∈ H) (e : range (flat z) = range (flat w))
    (i : ℕ) : ∃ j, F.r (z i) (w j) := by
  obtain ⟨j,a,_⟩ := (flat_range w _ _).mp
    (e.le ((flat_range z _ _).mpr ⟨i,rfl,mem_range_self 0⟩))
  exact ⟨j,a,Set.Subset.antisymm (recover_row hw e.le a) (recover_row hz e.ge a.symm)⟩

end IU355
