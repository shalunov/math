import IU1077StraightAction
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Stack
variable {s q : Stack} {d e t r u : Ray} {n : ℕ}

inductive Depth : ℕ → Stack → Prop
  | zero : Depth 0 root
  | next (n : ℕ) (s : Stack) : (∃ d, Down s d) → (∀ d, Down s d → Depth n (prev s d)) → Depth (n+1) s

theorem Depth.unique {m} (a : Depth n s) (b : Depth m s) : n = m := by
  induction a generalizing m with
  | zero =>
    cases b with
    | zero => rfl
    | next _ _ hx => obtain ⟨_,h⟩ := hx; exact h.elim
  | next _ _ hx _ ih =>
    obtain ⟨d,h⟩ := hx
    cases b with
    | zero => exact h.elim
    | next _ _ _ bp => exact congrArg Nat.succ (ih d h (bp d h))

theorem Depth.parent (ds : Depth n s) (h : Down s d) :
    ∃ m, n = m+1 ∧ Depth m (prev s d) := by
  cases ds with
  | zero => exact h.elim
  | next _ _ _ p => exact ⟨_,rfl,p d h⟩

theorem Depth.push (ds : Depth n s) : Sound s → ∀ d, Up s d → Depth (n+1) (grow s d) := by
  induction ds with
  | zero =>
    intro _ d _
    refine .next _ _ ⟨_,primary ..⟩ ?_
    intro t ht
    have he : t = J d := by
      rw [parents] at ht; simpa [extra,Flat,Near,Down] using ht
    rw [he,fetch]; exact .zero
  | next n s hx hp ih =>
    intro h d _
    refine .next _ _ ⟨_,primary ..⟩ ?_
    intro t ht
    rcases (parents ..).mp ht with h₁|⟨a,hf⟩
    · rw [h₁,fetch]; exact .next n s hx hp
    have ha : Adj d (side (J d) t) := by simpa only [JJ] using a.child
    obtain ⟨r,hr,ar⟩ := hf.2
    have hk := fetch_second ha hf
    have he : side d (side (J d) t) = t := by simpa only [JJ] using a.reflect
    rw [he] at hk
    rw [hk,level_eq h.clique hr ar]
    exact ih r hr (h.pop hr) _ (lower_up h hr ar hf.1)

theorem Depth.level (ds : Depth n s) (h : Sound s) (hd : Flat s d) :
    Depth n (advance s d) := by
  obtain ⟨r,hr,ar⟩ := hd.2
  obtain ⟨m,rfl,hp⟩ := ds.parent hr
  rw [hd.step,level_eq h.clique hr ar]
  exact hp.push (h.pop hr) _ (lower_up h hr ar hd.1)

def Measured (s : Record) := ∃ n, Depth n s.val

theorem Measured.move {s : Record} (h : Measured s) (d) : Measured (Straight.move d s) := by
  obtain ⟨n,ds⟩ := h
  change ∃ m, Depth m (advance s.val d)
  rcases split_dir s.val d with hd|hd|hd
  · obtain ⟨m,_,hp⟩ := ds.parent hd
    rw [hd.step]; exact ⟨_,hp⟩
  · exact ⟨_,ds.level s.property hd⟩
  rw [hd.step]; exact ⟨_,ds.push s.property _ hd⟩

def height (s : Record) := if h : Measured s then h.choose else 0

theorem altitude {s : Record} (h : Depth n s.val) : height s = n := by
  have hm : Measured s := ⟨_,h⟩
  rw [height,dite_eq_left hm]
  exact Depth.unique hm.choose_spec h

theorem lower {s : Record} (h : Measured s) (d : Ray) (he : height (move d s) ≤ height s) :
    Down s.val d ∨ (Flat s.val d ∧ height (move d s) = height s) := by
  obtain ⟨n,ds⟩ := h
  rcases split_dir s.val d with hd|hd|hd
  · exact .inl hd
  · exact .inr ⟨hd,(altitude (s := move d s) (ds.level s.property hd)).trans (altitude ds).symm⟩
  have ht : Depth (n+1) (move d s).val := by
    change Depth (n+1) (advance s.val d)
    rw [hd.step]; exact ds.push s.property _ hd
  rw [altitude ht,altitude ds] at he
  omega

theorem min_neighbor {s : Record} (h : Measured s) (a : Adj d e)
    (hd : height (move d s) ≤ height s) (he : height (move e s) ≤ height (move d s)) :
    Down s.val e := by
  rcases lower h _ (he.trans hd) with hh|⟨hf,hh⟩
  · exact hh
  rcases lower h _ hd with hw|⟨hw,_⟩
  · obtain ⟨n,ds⟩ := h
    obtain ⟨m,rfl,hm⟩ := ds.parent hw
    have ht : Depth m (move d s).val := by
      change Depth m (advance s.val d); rw [hw.step]; exact hm
    rw [hh,altitude ds,altitude ht] at he
    omega
  exact (no_level_face s.property.clique a hw hf).elim

end Straight

end
end IU1077.Cap.Development
