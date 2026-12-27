import IU1077StraightAdvance
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Stack
variable {s q : Stack} {d e t r u : Ray} {n : ℕ}

theorem upwards (h : Sound s) (hu : Up s d) (a : Adj d e) :
    advance (advance s d) (side d e) = advance s e := by
  rw [hu.step]
  rcases hu.neighbor a with hf|hf
  · rw [((secondary s a).mpr hf).step,fetch_second a hf,hf.step]
  have hx : Flat (grow s d) (side d e) :=
    ⟨fun k => hf.2 ((secondary s a).mp k).2,_,primary s d,a.child⟩
  rw [hx.step,level_eq (child_clique h.clique hu) (primary s d) a.child,
    fetch,a.reflect,hf.step]

theorem downwards (h : Sound s) (hd : Down s d) (a : Adj d e) :
    advance (advance s d) (side d e) = advance s e := by
  obtain ⟨hp,hg⟩ := h.back hd
  have hw := upwards (h.pop hd) hp a.child
  rw [hp.step,hg,a.reflect] at hw
  rw [hd.step,hw]

theorem no_level_face (c : Clique s) (a : Adj d e) (hd : Flat s d)
    (he : Flat s e) : False := by
  obtain ⟨p,hp,ap⟩ := hd.2
  obtain ⟨q,hq,aq⟩ := he.2
  rcases c hp hq with h|h
  · subst q; exact tri ap a aq.symm
  have hx := quad ap a aq.symm h.symm (by rintro rfl; exact he.1 hp)
  exact hd.1 (hx.symm ▸ hq)

theorem across (h : Sound s) (a : Adj d e) :
    advance (advance s d) (side d e) = advance s e := by
  rcases split_dir s d with hd|hd|hd
  · exact downwards h hd a
  · have ht : advance (advance s e) (side e d) = advance s d := by
      rcases split_dir s e with he|he|he
      · exact downwards h he a.symm
      · exact (no_level_face h.clique a hd he).elim
      exact upwards h he a.symm
    rw [← ht,a.symm.swap,retrace (h.step e)]
  exact upwards h hd a

theorem triangle (h : Sound s) (g i) :
    advance (advance s (.ab g)) (.bb i (tag i g)) = advance s (.ab (flip g i)) := by
  simpa only [(Turn.aa g i).side_eq] using across h (Turn.aa g i).adj

/-- Two directions that are at least three apart in the link. -/
def Far (d e : Ray) :=
  d ≠ e ∧ ¬Adj d e ∧ ∀ t, Adj d t → ¬Adj e t

def Single (s : Stack) (d : Ray) := ∀ ⦃e⦄, Down s e → e = d

theorem straight (c : Single s d) (a : Far d e) :
    Up s e ∧ Single (advance s e) (J e) := by
  have hu : Up s e := ⟨fun h => a.1 (c h).symm,by
    rintro ⟨r,hr,ha⟩; rw [c hr] at ha; exact a.2.1 ha⟩
  refine ⟨hu,?_⟩
  rw [hu.step]
  intro t ht
  rcases (parents ..).mp ht with hx|⟨ha,hf⟩
  · exact hx
  obtain ⟨r,hr,he⟩ := hf.2
  rw [c hr] at he
  exact (a.2.2 _ he (by simpa only [JJ] using ha.child)).elim

theorem first (d) : Up root d ∧ Single (advance root d) (J d) := by
  have hu : Up root d := by simp [Up,Near,Down]
  refine ⟨hu,?_⟩
  rw [hu.step]
  intro t ht
  rw [parents] at ht
  simpa [extra,Flat,Near,Down] using ht
end Straight

end
end IU1077.Cap.Development
