module
public import MixedScaleDemandExact
public import AdmittedDemandExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenReceiver.Demand
open MenuNormalization MenuCut MenuTail OpenMenu
open IU.ValencyUpper
noncomputable section
variable {P : Palette.{u}} {κ m : Cardinal.{u}} (D : Demand P κ m)

def StartsSet : Set D.Index := {i | D.up i = none}
def step (i j : D.Index) : Prop := ∃ x : D.X i, D.up j = some ⟨i,x⟩

theorem step_mono {i j : D.Index} (h : D.step i j) :
    (D.scale i).value ≤ (D.scale j).value := by
  obtain ⟨x,hx⟩ := h
  exact (D.pkt i).exitAbove x _ (D.tie hx)

theorem step_reached (j : D.Index) :
    ∃ i ∈ D.StartsSet, Relation.ReflTransGen D.step i j := by
  induction he : D.rank j using Nat.strong_induction_on generalizing j with
  | h n ih =>
    cases hu : D.up j with
    | none => exact ⟨j,hu,.refl⟩
    | some w =>
      rcases w with ⟨i,x⟩
      obtain ⟨a,ha,hp⟩ := ih _ ((D.proper hu).trans_eq he) _ rfl
      exact ⟨a,ha,hp.tail ⟨x,hu⟩⟩

theorem local_child_bound (hC : ∀ i x d, (D.pkt i).exit x = some d →
    Cardinal.mk (D.Children ⟨i,x⟩) ≤ d.value)
    (b : Cardinal.{u}) (hb : ℵ₀ ≤ b) (i : D.Index) (hi : (D.scale i).value ≤ b) :
    Cardinal.mk {j | D.step i j ∧ (D.scale j).value ≤ b} ≤ b := by
  let F (x : D.X i) := {j : D.Children ⟨i,x⟩ // (D.scale j.val).value ≤ b}
  have hF (x : D.X i) : Cardinal.mk (F x) ≤ b := by
    cases hX : (D.pkt i).exit x with
    | none =>
      have hE : IsEmpty (F x) := ⟨fun j => by
        have hh := D.tie j.val.property
        rw [hX] at hh
        cases hh⟩
      simp
    | some d =>
      by_cases hD : d.value ≤ b
      · exact (Cardinal.mk_subtype_le _).trans ((hC i x d hX).trans hD)
      · have hE : IsEmpty (F x) := ⟨fun j => by
          have he := Option.some.inj ((D.tie j.val.property).symm.trans hX)
          exact hD (he ▸ j.property)⟩
        simp
  have hS : Cardinal.mk (Σ x : D.X i,F x) ≤ b := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_sum _ (fun _ => b) hF).trans (by
      rw [Cardinal.sum_const']
      exact (mul_le_mul' ((D.pkt i).point_bound.trans hi) le_rfl).trans_eq (Cardinal.mul_eq_self hb))
  let g (a : Σ x : D.X i,F x) : D.Index := a.2.val.val
  have hSub : {j | D.step i j ∧ (D.scale j).value ≤ b} ⊆ Set.range g := by
    rintro j ⟨⟨x,hx⟩,hj⟩
    exact ⟨⟨x,⟨⟨j,hx⟩,hj⟩⟩,rfl⟩
  exact (Cardinal.mk_le_mk_of_subset hSub).trans (Cardinal.mk_range_le.trans hS)

theorem below_budget (hC : ∀ i x d, (D.pkt i).exit x = some d →
    Cardinal.mk (D.Children ⟨i,x⟩) ≤ d.value)
    (b : Cardinal.{u}) (hb : ℵ₀ ≤ b)
    (hS : Cardinal.mk {i : D.StartsSet // (D.scale i.val).value ≤ b} ≤ b) :
    Cardinal.mk {i | (D.scale i).value ≤ b} ≤ b :=
  packet_level_budget D.step (fun i => (D.scale i).value) D.StartsSet b hb
    (fun {_ _} h => D.step_mono h) hS (D.local_child_bound hC b hb) D.step_reached

def AtLevel (d : DegreeCode κ) := {i : D.Index // D.scale i = d}

theorem exact_budget (hC : ∀ i x d, (D.pkt i).exit x = some d →
    Cardinal.mk (D.Children ⟨i,x⟩) ≤ d.value)
    (d : DegreeCode κ) (hb : ℵ₀ ≤ d.value)
    (hS : Cardinal.mk {i : D.StartsSet // (D.scale i.val).value ≤ d.value} ≤ d.value) :
    Cardinal.mk (D.AtLevel d) ≤ d.value :=
  (Cardinal.mk_le_mk_of_subset (fun i (h : D.scale i = d) => (congrArg DegreeCode.value h).le)).trans
    (D.below_budget hC d.value hb hS)

def packetAt (d : DegreeCode κ) (i : D.AtLevel d) : Packet P κ m d.value :=
  congrArg DegreeCode.value i.property ▸ D.pkt i.val

def request (d : DegreeCode κ) (h : Cardinal.mk (D.AtLevel d) ≤ d.value) :
    Menu (Packet P κ m d.value) d.value :=
  ⟨Set.range (D.packetAt d),Cardinal.mk_range_le.trans h⟩

def bankAdmission (M : Bank P κ m)
    (hR : ∀ d, Cardinal.mk (D.AtLevel d) ≤ d.value)
    (hC : ∀ i x d, (D.pkt i).exit x = some d → Cardinal.mk (D.Children ⟨i,x⟩) ≤ d.value)
    (hM : ∀ d, D.request d (hR d) ≤ (⟨M.menu d,M.menuBound d⟩ : Menu _ _)) :
    D.Admission M where
  output i :=
    let h := hM (D.scale i) (D.packetAt (D.scale i) ⟨i,rfl⟩) ⟨⟨i,rfl⟩,rfl⟩
    ⟨h.choose,h.choose_spec.1⟩
  embed i :=
    let h := hM (D.scale i) (D.packetAt (D.scale i) ⟨i,rfl⟩) ⟨⟨i,rfl⟩,rfl⟩
    h.choose_spec.2.some
  startBound d :=
    (Cardinal.mk_le_mk_of_subset (fun _ (h : _ ∧ _) => h.2)).trans (hR d)
  childBound := hC

#print axioms local_child_bound
#print axioms exact_budget
#print axioms bankAdmission
end
end IU.Root.BlockIncidence.OpenReceiver.Demand
