import IU851Kappa
import IU851Completion

open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical

/-- Equality modulo the completed law, stated directly on two predicates
over the model's carrier. -/
def ModCoin (M : Model.{u}) (coin : M.obj) (P Q : M.obj → Prop) :=
  ∃ E, Borel M E ∧ read M coin E = M.empty ∧
    ∀ r, M.mem r (C M) → ¬ M.mem r E → (P r ↔ Q r)

/-- Zero-one section law, expressed solely through the coded measure κ.
The full set may depend on the tested internal relation H. -/
def LawCommutation (M : Model.{u}) (Y κ : M.obj) :=
  ∃ coin, Fair M coin ∧ ∀ H, Rel M Y H →
    ∃ B, M.sub B Y ∧ read M κ B = M.one ∧
      ∀ y, M.mem y B → ModCoin M coin
        (fun r => read M κ (row M Y H r) = M.one) (fun r => M.atPair H r y)

/-- The graph of the push of the completed Borel law, with no choice
function assigning Borel hulls. Both the graph and q belong to M. -/
def PushGraph (M : Model.{u}) (Y q μ κ : M.obj) :=
  ∀ t, M.mem t κ ↔ ∃ A z, M.sub A Y ∧ Sandwich M μ (pre M q A) z ∧ t = M.ordered A z

def LawRepresentation (M : Model.{u}) (Y q κ : M.obj) :=
  ∃ μ, BorelProb M μ ∧ PushGraph M Y q μ κ

theorem row_coincidence (Y W H r : M.obj) (hr : M.mem r (C M)) :
    M.mem r (hit M Y W H) ↔ read M (kappa M Y W) (row M Y H r) = M.one := by
  rw [mem_hit,and_iff_right hr,kappa_one W (row_sub Y H r)]

theorem column_coincidence (Y W H coin y : M.obj) :
    AEEqual M coin (hit M Y W H) (col M H y) ↔
      ModCoin M coin (fun r => read M (kappa M Y W) (row M Y H r) = M.one)
        (fun r => M.atPair H r y) := by
  apply exists_congr
  intro E
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro hr
  rw [row_coincidence Y W H r hr,mem_col,and_iff_right hr]

theorem laws_commute_iff {Y W : M.obj} (h : Ultra M Y W) :
    Commutes M Y W ↔ LawCommutation M Y (kappa M Y W) := by
  constructor
  · rintro ⟨coin,c,t⟩
    refine ⟨coin,c,fun H r => ?_⟩
    obtain ⟨B,b,e⟩ := t H r
    have sb := (M.power_spec Y B).mp (h.typed _ b)
    exact ⟨B,sb,(kappa_one W sb).mpr b,fun y hy =>
      (column_coincidence Y W H coin y).mp (e y hy)⟩
  · rintro ⟨coin,c,t⟩
    refine ⟨coin,c,fun H r => ?_⟩
    obtain ⟨B,sb,b,e⟩ := t H r
    exact ⟨B,(kappa_one W sb).mp b,fun y hy =>
      (column_coincidence Y W H coin y).mpr (e y hy)⟩

theorem push_iff_completed (Y q W : M.obj) {μ : M.obj} (m : BorelProb M μ) :
    PushGraph M Y q μ (kappa M Y W) ↔
    ∀ A, M.sub A Y → CompletedAt M μ (pre M q A) (ind M W A) := by
  constructor
  · intro h A ha
    have e : M.mem (M.ordered A (ind M W A)) (kappa M Y W) :=
      (indicator_spec Y W _).mpr ⟨A,ha,rfl⟩
    obtain ⟨B,z,_,s,eq⟩ := (h _).mp e
    obtain ⟨u,v⟩ := op_inj (M:=M) eq
    subst B
    rw [v]
    exact (completion_iff_sandwich m).mpr s
  · intro h t
    rw [indicator_spec Y W t]
    constructor
    · rintro ⟨A,ha,rfl⟩
      exact ⟨A,_,ha,(completion_iff_sandwich m).mp (h A ha),rfl⟩
    · rintro ⟨A,z,ha,s,rfl⟩
      have e := completed_unique m ((completion_iff_sandwich m).mpr s) (h A ha)
      exact ⟨A,ha,congrArg (M.ordered A) e⟩

theorem laws_represent_iff (Y q W : M.obj) :
    Represents M Y q W ↔ LawRepresentation M Y q (kappa M Y W) :=
  exists_congr fun _ => and_congr_right fun m => (push_iff_completed Y q W m).symm

/-- A single model, quotient map, target and actual internal graph across
the two translations. The outstanding zero-one theorem is not a premise. -/
theorem representation_851_transport (ad : AD M) (Y q W : M.obj)
    (hq : Surjection M Y q) (hc : CountableFibres M Y q) (h : Ultra M Y W) :
    ∃ κ, Indicators M Y W κ ∧ Probability M Y (fun A => M.sub A Y) κ ∧
      (∀ A, M.sub A Y → read M κ A = M.empty ∨ read M κ A = M.one) ∧
      (∀ y, M.mem y Y → ∃ f, Into M (fibre M q y) M.omega f ∧
        ∀ x z, M.mem x (fibre M q y) → M.mem z (fibre M q y) →
          read M f x = read M f z → x = z) ∧
      (∀ A B, M.sub A Y → M.sub B Y → pre M q A = pre M q B → A = B) ∧
      (Commutes M Y W ↔ LawCommutation M Y κ) ∧
      (Represents M Y q W ↔ LawRepresentation M Y q κ) ∧
      ((Commutes M Y W ↔ Represents M Y q W) ↔
        (LawCommutation M Y κ ↔ LawRepresentation M Y q κ)) :=
  ⟨kappa M Y W,indicator_spec _ _,kappa_probability ad h,kappa_binary Y W,hc,
    fun _ _ a b => pre_injective hq a b,laws_commute_iff h,laws_represent_iff _ _ _,
    iff_congr (laws_commute_iff h) (laws_represent_iff _ _ _)⟩

#print axioms representation_851_transport
end IU851
