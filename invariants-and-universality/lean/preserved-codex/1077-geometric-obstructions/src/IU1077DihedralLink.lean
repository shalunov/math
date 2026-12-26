import IU1077LinkSegments
set_option autoImplicit false
namespace IU1077.Cap.Development
open DihedralGroup
noncomputable section

/-- Certificate inverse for the nonzero ordered differences of the
nine reflection indices. Entry zero is unused. -/
def revDiff (d : ZMod 73) : Slot × Slot :=
  ([(0,0),(0,1),(3,4),(4,5),(5,6),(3,5),(6,7),(4,6),(7,8),(3,6),
    (5,7),(8,0),(8,1),(4,7),(6,8),(3,7),(1,2),(0,2),(5,8),(7,0),
    (7,1),(4,8),(2,3),(3,8),(2,4),(6,0),(6,1),(2,5),(8,2),(5,0),
    (5,1),(2,6),(4,0),(4,1),(3,0),(3,1),(7,2),(2,7),(1,3),(0,3),
    (1,4),(0,4),(6,2),(1,5),(0,5),(2,8),(5,2),(1,6),(0,6),(4,2),
    (8,3),(3,2),(8,4),(1,7),(0,7),(8,5),(2,0),(2,1),(7,3),(8,6),
    (7,4),(1,8),(0,8),(7,5),(6,3),(8,7),(6,4),(7,6),(5,3),(6,5),
    (5,4),(4,3),(1,0)] : List (Slot × Slot)).getD d.val (0,0)

set_option maxHeartbeats 1200000 in
theorem offsets : ∀ i j : Slot, i ≠ j →
    offset j - offset i ≠ 0 ∧ revDiff (offset j - offset i) = (i,j) := by
  decide +kernel

theorem segment_pos {I : Type} {P : I → Subgroup E} {i n g}
    (hs : Segment P i n g) : 0 < n := by cases hs <;> omega

theorem head_a {i n g} (hs : Segment A i (n+2) g) :
    ∃ j h, i ≠ j ∧ Segment A j (n+1) h ∧ δ g = sr (offset i)*δ h := by
  cases hs with
  | cons hg hn hij ht =>
    exact ⟨_,_,hij,ht,by rw [map_mul,a_nonzero hg hn,a_coords]; rfl⟩

theorem tail_a {i g} (hs : Segment A i 1 g) : δ g = sr (offset i) := by
  cases hs with
  | single hg hn => rw [a_nonzero hg hn,a_coords]; rfl
  | cons _ _ _ ht => have := segment_pos ht; omega

theorem a_bound : LinkBound A 6 := by
  intro i n g hs hn he
  have hm : δ g = DihedralGroup.r 0 := by rw [he,map_one,r_zero]
  have hp := segment_pos hs
  rcases show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega with h|h|h|h|h
  · subst n
    rw [tail_a hs] at hm
    contradiction
  · subst n
    obtain ⟨j,u,hij,hj,ea⟩ := head_a hs
    rw [ea,tail_a hj,sr_mul_sr] at hm
    exact (offsets i j hij).1 (DihedralGroup.r.inj hm)
  · subst n
    obtain ⟨j,u,_,hj,ea⟩ := head_a hs
    obtain ⟨k,v,_,hk,eb⟩ := head_a hj
    rw [ea,eb,tail_a hk,sr_mul_sr,sr_mul_r] at hm
    contradiction
  · subst n
    obtain ⟨j,u,hij,hj,ea⟩ := head_a hs
    obtain ⟨k,v,hjk,hk,eb⟩ := head_a hj
    obtain ⟨l,w,hkl,hl,ec⟩ := head_a hk
    rw [ea,eb,ec,tail_a hl,← mul_assoc,sr_mul_sr,sr_mul_sr,r_mul_r] at hm
    have eq := eq_neg_of_add_eq_zero_left (DihedralGroup.r.inj hm)
    rw [neg_sub] at eq
    have ha := (offsets i j hij).2
    rw [eq,(offsets l k hkl.symm).2] at ha
    exact hjk (congrArg Prod.snd ha.symm)
  subst n
  obtain ⟨j,u,_,hj,ea⟩ := head_a hs
  obtain ⟨k,v,_,hk,eb⟩ := head_a hj
  obtain ⟨l,w,_,hl,ec⟩ := head_a hk
  obtain ⟨m,o,_,hmo,ed⟩ := head_a hl
  rw [ea,eb,ec,ed,tail_a hmo,sr_mul_sr,sr_mul_r,sr_mul_sr,sr_mul_r] at hm
  contradiction

end
end IU1077.Cap.Development
