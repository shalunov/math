import Abelian1639
import Binary1639
import Internal1639
import Upper1639

/-! §16.3.9. Compute both joint numbers from an internal family and an
obstruction that applies even to arbitrary group hosts. The indexing type
is in the cardinal's universe. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
namespace IU1639
universe u

def HasFamily (internal : Bool) (κ : Cardinal.{u}) (E : Equations) (q : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (Y : I → Type u) (inst : ∀ i, Group (Y i)), letI := inst
    #I = q ∧ (∀ i, #(Y i) ≤ κ) ∧ (internal = true → ∀ i, GroupModels E (Y i)) ∧
    GroupCover κ E Y

def joint (internal : Bool) (κ : Cardinal.{u}) (E : Equations) : Cardinal.{u} :=
  sInf {q | HasFamily internal κ E q}

/-- An internal witness of the precise size and a simultaneous lower
obstruction. In particular the sharp number is attained in both classes. -/
structure SharpAt (κ : Cardinal.{u}) (E : Equations) (q : Cardinal.{u}) : Prop where
  witness : HasFamily true κ E q
  lower : ∀ (I : Type u) (Y : I → Type u) [∀ i, Group (Y i)],
    (∀ i, #(Y i) ≤ κ) → GroupCover κ E Y → q ≤ #I

variable {κ q d : Cardinal.{u}} {E : Equations}

theorem SharpAt.minimum (h : SharpAt κ E q) (t : Bool) :
    IsLeast {r | HasFamily t κ E r} q := by
  obtain ⟨I,Y,inst,hI,hY,hE,hcov⟩ := h.witness
  refine ⟨⟨I,Y,inst,hI,hY,fun _ => hE rfl,hcov⟩,?_⟩
  rintro r ⟨J,Z,_,hJ,hZ,_,hC⟩
  exact (h.lower J Z hZ hC).trans_eq hJ

theorem SharpAt.numbers (h : SharpAt κ E q) :
    joint true κ E = q ∧ joint false κ E = q :=
  ⟨(h.minimum true).csInf_eq, (h.minimum false).csInf_eq⟩

theorem positive (hk : ℵ₀ ≤ κ) (E : Equations) {I : Type u}
    (Y : I → Type u) [∀ i, Group (Y i)] (h : GroupCover κ E Y) : 1 ≤ #I := by
  have hE : GroupModels E PUnit.{u+1} := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨i,_⟩ := h PUnit.{u+1} (mk_punit.trans_le (one_le_aleph0.trans hk)) hE
  exact Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr ⟨i⟩)

theorem first_bound (hk : ℵ₀ ≤ κ) (ha : AbelianLaw.{u} E) : SharpAt κ E 1 := by
  obtain ⟨H,inst,hH,hm,hr⟩ := abelian_host hk ha
  refine ⟨⟨PUnit.{u+1},fun _ => H,fun _ => inst,mk_punit,fun _ => hH,
    fun _ _ => hm,?_⟩,fun _ Y _ _ h => positive hk E Y h⟩
  exact fun G _ hG hE => ⟨PUnit.unit,hr G hG hE⟩

theorem middle_bound (hk : ℵ₀ ≤ κ) (hc : (2 : Cardinal.{u}) ^ ℵ₀ = Order.succ κ)
    (hu : ArrayNumber 2 κ κ Bitslot.{u} = Order.succ κ)
    (hl : GroupLaw.{u} E) (ha : ¬ AbelianLaw.{u} E) : SharpAt κ E (Order.succ κ) := by
  obtain ⟨H,inst,_,_,F,_,hF,hm,hR⟩ := middle_chain hk hc hu.le hl
  refine ⟨⟨Slot (Order.succ κ),fun i => F i,fun i => inferInstanceAs (Group (F i)),
    mk_ord_toType _,hF,fun _ => hm,?_⟩,?_⟩
  · intro G _ hG hE
    obtain ⟨i,hi⟩ := hR G hG hE
    exact ⟨i,hi i le_rfl⟩
  · unfold AbelianLaw at ha
    push Not at ha
    obtain ⟨G,_,hG,a,b,hab⟩ := ha
    exact fun _ Y _ hY hC => hu.ge.trans (binary_lower hk hG a b hab Y hY hC)

theorem last_bound (hr : κ.IsRegular) (hk : ℵ₀ < κ) (hb : HypothesisB κ d)
    (hp : (2 : Cardinal.{u}) ^ κ = 2 ^ d) (hl : ¬ GroupLaw.{u} E) :
    SharpAt κ E (2 ^ d) := by
  have lo := ((group_boundary E hr hk).2 hl d hb).1
  obtain ⟨I,Y,inst,hI,hY,hm,hcov⟩ := internal_count E hk.le
  exact ⟨⟨I,Y,inst,le_antisymm (hI.trans_eq hp) (lo I Y hY hcov),hY,fun _ => hm,hcov⟩,lo⟩

end IU1639
