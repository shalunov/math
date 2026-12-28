import IU1077RailClosure
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

open Alphabet
variable {B : ℕ} (hh : W.FourPoint δ) (l : 50000*(B+1) ≤ m)
  {E : Type} [Group E] (f : G →* E) (he : f.ker = normalClosure ({t} : Set G))

include A hh l he
/-- The natural word metric on the quotient by the mixed relation. -/
theorem metric_four {V : Alphabet E} (pr : W.Projects V f) :
    V.FourPoint (2*A.shade+1) := by
  have ft : f t = 1 := MonoidHom.mem_ker.mp (by rw [he]; exact subset_normalClosure rfl)
  apply V.bends_four
  intro x y z p mark
  by_contra! far
  obtain ⟨a,ha,_⟩ := lift_from pr 1 x
  obtain ⟨u,hu,o⟩ := lift_from pr a p
  obtain ⟨b,hb,l₁⟩ := lift_from pr u y
  obtain ⟨d,hd,m₁⟩ := lift_from pr b z
  obtain ⟨v,hv,r⟩ := lift_from pr d x
  have ab : W.d a u + W.d u b = V.d (f a) (f b) := by
    rw [o,l₁,ha,hu,hb,mark]
  have opt : W.d a b = V.d (f a) (f b) :=
    le_antisymm ((W.d_triangle ..).trans ab.le) (project_le pr _ _)
  have bad : A.Detour V f A.shade u a b b d d v v :=
    ⟨ab.trans opt.symm,opt,A.trivial_gap _,⟨by rw [m₁,hd],by rw [hu,hb,hd]; exact far.1⟩,
      A.trivial_gap _,⟨by rw [r,hv],by rw [hu,hd,hv]; exact far.2⟩,
      A.trivial_gap _,hv.trans ha.symm⟩
  obtain ⟨a',b',c',d',e',l',v',q,min⟩ := A.minimize bad
  have j := A.close_lift hh l f he pr q min
  subst v'
  exact A.impossible pr ft (by omega) hh q

end
end IU1077.Spin.Marking
