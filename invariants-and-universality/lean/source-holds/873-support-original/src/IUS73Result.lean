import IUS73Internal
/-! Exact support result attained and the equivalence at the original
receiver. The exclusion of the diffuse fixed-parameter case is open. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

theorem finite_support (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b) :
    FiniteNonempty (M:=M) (essentials I a H) ∧
    M.sub (computed I a H) (essentials I a H) ∧
    ∃ (l : Listing M (essentials I a H)) (K D₀ : M.obj),
      l.Factors I a H K ∧ M.mem D₀ (coins M I a) ∧ Determines I a H D₀ ∧
      ∀ v, M.mem v D₀ → Agreement I a H K l v :=
  ⟨size ad d h,computed_sub ad d h,common_set ad d h⟩

theorem row_iff (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b)
    (i : N M) (e : M.mem i.v (essentials I a H)) :
    M.mem (rowEvent I H i) (coins M I a) ↔ ¬suspects I a H b i := by
  rw [row_test a H i (essentials_sub I a H _ e)]
  exact ⟨fun r p => suspects_miss ad d p r,
    fun t => byContradiction fun v => t (missing_suspects ad d h e v)⟩

def Failure (M : Model.{u}) :=
  ∃ I a H b, lists M I a ∧ ImageLaw I a H b ∧
    ∃ i : N M, M.mem i.v (essentials I a H) ∧ suspects I a H b i

theorem remaining (M : Model.{u}) : Needed872 M ↔ (AD M → ¬Failure M) := by
  constructor
  · rintro r ad ⟨I,a,H,b,d,h,i,e,s⟩
    exact (row_iff ad d h i e).mp ((r ad I a d H b h).2.2 i e) s
  intro r ad I a d H b h
  exact ⟨finite_essentials ad d h,supports ad d h,fun i e =>
    (row_iff ad d h i e).mpr fun s => r ad ⟨I,a,H,b,d,h,i,e,s⟩⟩

theorem failure_of_missing_jump (M : Model.{u}) (h : ¬IU873.Printed M) :
    AD M ∧ Failure M := by
  have p : ¬(AD M → ¬Failure M) :=
    fun q => h (receiver_873 M ((remaining M).mpr q))
  exact ⟨(not_imp.mp p).1,not_not.mp (not_imp.mp p).2⟩
end IU873Support
