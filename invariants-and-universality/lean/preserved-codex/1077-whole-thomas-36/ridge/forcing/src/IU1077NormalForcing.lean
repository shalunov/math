import IU1077ForceCore
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

def wrapped (M : Stage) (x : Seed) :=
  (normalClosure ({M.π x} : Set M.Q)).comap M.π

instance wrapped_normal (M : Stage) (x : Seed) : (wrapped M x).Normal :=
  Subgroup.normal_comap _

def TorsionLetters (M : Stage) := ∀ s : Letter, IsOfFinOrder (M.π s.val)

theorem kill_normal_stop {x : Seed} {M : Stage} (t : Eligible M) (nz : M.π x ≠ 1)
    (tl : TorsionLetters L) (n : ℕ) (s : Letter) : ¬ LetterStop M n (wrapped L x) s := by
  intro b
  let H := wrapped L x
  have := (inferInstance : H.Normal).map M.π (QuotientGroup.mk'_surjective _)
  have ne : (H.map M.π).normalCore ≠ ⊥ := by
    rw [Subgroup.normalCore_eq_self]
    intro e
    have k : x ∈ H := subset_normalClosure (Set.mem_singleton _)
    have q := mem_map_of_mem M.π k
    rw [e] at q
    exact nz (mem_bot.mp q)
  obtain ⟨m,pm,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp (tl s)
  have hm : s.val^m ∈ H := by
    change L.π (s.val^m) ∈ normalClosure ({L.π x} : Set L.Q)
    rw [map_pow,eq]
    exact one_mem _
  obtain ⟨a,ha,g⟩ := solve_core t s ne pm (by rw [← map_pow]; exact mem_map_of_mem _ hm) n
  exact b.2 a ha g

include h in
theorem force_wrapped (li : Listed L) (tl : TorsionLetters L)
    {x : Seed} (ne : L.π x ≠ 1) {S : Set Seed} (fin : S.Finite) :
    ∃ a : Letter → wrapped L x, Eligible (force L (wrapped L x) a) ∧
      keeps L (force L (wrapped L x) a) S := by
  obtain ⟨n,_,incl⟩ := seedWords.finite_request ((fin.insert 1).insert x) 0
  let : Finite Letter := seedWords.finite.to_subtype
  let : Fintype Letter := Fintype.ofFinite _
  rcases finite_letters h li n (wrapped L x) Finset.univ with ⟨M,s,g,k⟩|⟨a,z⟩
  · have nz : M.π x ≠ 1 := fun q => ne ((g.2.2 x (incl (by simp)) 1
      (incl (by simp)) (q.trans (map_one _).symm)).trans (map_one _))
    exact (kill_normal_stop g.2.1 nz tl n s k).elim
  rw [full_assignment] at z
  exact ⟨a,z.2.1,fun u hu v hv => z.2.2 _ (incl (by simp [hu])) _ (incl (by simp [hv]))⟩

end
end IU1077.Cap.Filling
