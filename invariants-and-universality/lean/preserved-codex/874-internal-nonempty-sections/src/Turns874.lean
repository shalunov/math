import Link874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}

def color (i : N B) := hi (div2 i)
theorem halfNum {i : Γ → N B} (g : Num A i) : Num A (fun a => div2 (i a)) :=
  (FnV.fixed (compDiv (M:=B) id).1).call g

theorem color_even (i : N B) : color (ev i) = 0 := by rw [color,div_even,hi_cp]
theorem color_odd (i : N B) : color (S (ev i)) = 1 := by rw [color,div_odd,hi_cp]

theorem color_flip (i : N B) : (color i).v ≠ (color (S i)).v := by
  rcases parity i with ⟨j,rfl|rfl⟩
  · rw [color_even,color_odd]
    exact fun e => nz (N.ext e.symm)
  · rw [color_odd,← evS,color_even]
    exact fun e => nz (N.ext e)

variable (z : ZF B.toSets)
include z
theorem turn_bit {v : B.obj} (h : B.mem v B.two) : v = B.empty ∨ v = B.one := by
  rcases (z.succ_mem _ _).mp h with p|p
  · exact .inl (((z.succ_mem _ _).mp p).resolve_left (B.empty_spec _))
  · exact .inr p

theorem turn_color (i : N B) {b : B.obj} (h : turn B.toSets i.v b) :
    b = (color i).v := by
  obtain ⟨v,m,e,g,rfl⟩ := h
  have r : ∀ j : N B, j ≤ i → read B v j.v = (color j).v := by
    refine D.ind (r := fun j => j ≤ i → read B v j.v = (color j).v) ?_ ?_ ?_
    · have a := Num.norm (V.root B)
      exact (a.le (Num.const i)).imp (((V.const v).rd a.v).eq (halfNum a).hi.v)
    · intro _
      have c : color (0 : N B) = 0 := by simpa only [ev0] using color_even (0 : N B)
      rw [c]
      exact (on_map z m (ltS.mpr (zle i) : (0 : N B) < S i)).trans e
    · intro j ih f
      have l := Sle.mp f
      have u : B.mem (B.succ j.v) (B.succ i.v) := ss.mpr l
      have k := ih (le_of_lt l)
      rw [on_map z m (ltS.mpr (le_of_lt l) : j < S i)] at k
      change read B v (B.succ j.v) = _
      rw [on_map z m u]
      have t := g _ l
      rw [k] at t
      have c := color_flip j
      have b' : B.mem (color (S j)).v B.two := by
        rcases parity (S j) with ⟨a,w|w⟩
        · rw [w,color_even]; exact (ltS.mpr (zle 1) : (0 : N B) < S 1)
        · rw [w,color_odd]; exact next (1 : N B)
      have a' := (m.2 _ (ltS.mpr (le_of_lt l) : j < S i)).1
      rw [k] at a'
      rcases turn_bit z a' with a|a <;> rcases turn_bit z (m.2 _ u).1 with r|r <;>
        rcases turn_bit z b' with d|d <;> first
        | exact r.trans d.symm
        | exact False.elim (t (a.trans r.symm))
        | exact False.elim (c (a.trans d.symm))
  exact (on_map z m (next i)).symm.trans (r _ (refl _))

#print axioms turn_color
end IU874.Link
