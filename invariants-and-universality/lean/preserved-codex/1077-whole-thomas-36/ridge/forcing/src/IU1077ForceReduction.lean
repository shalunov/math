import IU1077ForceLetter
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

include h in
theorem letter_failure {R : ℕ} {H : Subgroup Seed} (l : Listed L)
    (inf : Infinite (H.map L.π)) (nc : ¬ IsCyclic (H.map L.π)) (stop : ForceStop L R H) :
    ∃ M : Stage, Listed M ∧ Eligible M ∧ keeps L M (seedWords.ball R) ∧
    Infinite (H.map M.π) ∧ ¬ IsCyclic (H.map M.π) ∧
      ∃ (n : ℕ) (s : Letter), R ≤ n ∧ LetterStop M n H s := by
  obtain ⟨a,ha,b,hb,_,ne,_⟩ := subgroup_axes h inf nc
  obtain ⟨n,big,q⟩ := seedWords.finite_request
    ((Set.finite_singleton (a*b)).insert (b*a)) R
  let : Finite Letter := seedWords.finite.to_subtype
  let : Fintype Letter := Fintype.ofFinite Letter
  rcases finite_letters h l n H Finset.univ with ⟨M,s,⟨ls,t,k⟩,r⟩|⟨u,v⟩
  · have no : ¬ Commute (M.π b) (M.π a) := by
      intro c
      have e := k (b*a) (q (by simp)) (a*b) (q (by simp)) (by rw [map_mul,map_mul]; exact c)
      rw [map_mul,map_mul] at e
      exact ne e
    obtain ⟨i,j⟩ := inf_image a b ha hb no t
    exact ⟨M,ls,t,fun _ hx _ hy => k _ (seedWords.mono big hx) _ (seedWords.mono big hy),
      i,j,n,s,big,r⟩
  rw [full_assignment] at v
  exact (stop.2.2.2 u ⟨v.2.1,fun _ hx _ hy =>
    v.2.2 _ (seedWords.mono big hx) _ (seedWords.mono big hy)⟩).elim

theorem single_failure (bad : ¬ KazhdanExists) :
    ∃ L : Stage, Listed L ∧ Eligible L ∧ Kazhdan L.Q ∧
      ∃ (R : ℕ) (H : Subgroup Seed) (s : Letter),
        H.FG ∧ Infinite (H.map L.π) ∧ ¬ IsCyclic (H.map L.π) ∧ LetterStop L R H s := by
  obtain ⟨M,l,_,e,_,R,H,q,i,j⟩ := forcing_failure bad
  obtain ⟨N,ls,g,_,a,b,n,s,_,r⟩ := letter_failure e l i j q
  exact ⟨N,ls,g,stage_property _,n,H,s,q.1,a,b,r⟩

end
end IU1077.Cap.Filling
