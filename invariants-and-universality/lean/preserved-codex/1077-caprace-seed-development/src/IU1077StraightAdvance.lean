import IU1077StraightLayers
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Stack
variable {s q : Stack} {d e t r u : Ray} {n : ℕ}

theorem other_parent (h : Sound s) (hu : Up s d) (a : Adj d e)
    (hf : Flat s e) (hq : Sound (level s e)) :
    Up (level s e) (J (side d e)) ∧ grow (level s e) (J (side d e)) = grow s d := by
  obtain ⟨r,hr,ar⟩ := hf.2
  obtain ⟨hk,hl⟩ := level_return h hr ar hf.1
  have hd : Down (level s e) (side e r) := by
    rw [level_eq h.clique hr ar,ar.swap]
    exact primary _ _
  have he : side e r ≠ side e d := by
    intro he
    have ht : r = d := ar.symm.reflect.symm.trans
      ((congrArg (side (J e)) he).trans a.symm.reflect)
    exact hu.1 (ht ▸ hr)
  have hh := beyond hq.clique hd ar.symm.child.symm a.symm.child he hk.1
  rw [← a.swap]
  refine ⟨hh,?_⟩
  rw [pair_eq hq.clique hh a.symm.child.symm hk,pair_eq h.clique hu a hf,
    a.symm.other,hl,← a.symm.swap]
  exact pair_swap a.child.ne.symm _ _

theorem Sound.grow_sound (h : Sound s) : ∀ d, Up s d → Sound (grow s d) := by
  induction h with
  | good s hc hp hb ih =>
    intro d hu
    have hs := Sound.good s hc hp hb
    have step (x) (hx : Down (grow s d) x) :
        Sound (prev (grow s d) x) ∧ Up (prev (grow s d) x) (J x) ∧
          grow (prev (grow s d) x) (J x) = grow s d := by
      rcases (parents ..).mp hx with h₁|⟨a,hf⟩
      · subst x; rw [fetch,JJ]; exact ⟨hs,hu,rfl⟩
      have ha : Adj d (side (J d) x) := by simpa only [JJ] using a.child
      obtain ⟨r,hr,ar⟩ := hf.2
      have hl : Sound (level s (side (J d) x)) := by
        rw [level_eq hc hr ar]
        exact ih r hr _ (lower_up hs hr ar hf.1)
      have hm := other_parent hs hu ha hf hl
      have hk := fetch_second ha hf
      have he : side d (side (J d) x) = x := by simpa only [JJ] using a.reflect
      rw [he] at hm hk
      rw [hk]
      exact ⟨hl,hm⟩
    exact .good _ (child_clique hc hu) (fun x hx => (step x hx).1)
      (fun x hx => (step x hx).2)

def advance (s : Stack) (d : Ray) : Stack :=
  if Down s d then prev s d else if Near s d then level s d else grow s d

theorem Down.step (h : Down s d) : advance s d = prev s d := by simp [advance,h]
theorem Flat.step (h : Flat s d) : advance s d = level s d := by simp [advance,h.1,h.2]
theorem Up.step (h : Up s d) : advance s d = grow s d := by simp [advance,h.1,h.2]

theorem split_dir (s d) : Down s d ∨ Flat s d ∨ Up s d := by
  unfold Flat Up; tauto

theorem Sound.step (h : Sound s) (d) : Sound (advance s d) := by
  rcases split_dir s d with hd|hd|hd
  · rw [hd.step]; exact h.pop hd
  · obtain ⟨r,hr,ar⟩ := hd.2
    rw [hd.step,level_eq h.clique hr ar]
    exact (h.pop hr).grow_sound _ (lower_up h hr ar hd.1)
  rw [hd.step]; exact h.grow_sound d hd

theorem retrace (h : Sound s) (d) : advance (advance s d) (J d) = s := by
  rcases split_dir s d with hd|hd|hd
  · rw [hd.step,(h.back hd).1.step,(h.back hd).2]
  · obtain ⟨r,hr,ar⟩ := hd.2
    obtain ⟨hk,hl⟩ := level_return h hr ar hd.1
    rw [hd.step,hk.step,hl]
  rw [hd.step,(primary ..).step,fetch]

end Straight

end
end IU1077.Cap.Development
