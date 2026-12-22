module
public import FiniteMenuGuestAgreement
@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section
variable {N I : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) (B : FiniteBanks D)

def FiniteAdmitted (x : D.RawCopies) : Prop :=
  ∀ r hGrow hEntry, x.2 r hGrow hEntry ∈ finiteBankOf D B x.1 r

abbrev FiniteAdmittedProfile (x : N) :=
  {p : D.Profile x // FiniteAdmitted D B ⟨x,p⟩}

/-- The actual complete admissible lists over one named point have at most
m_b choices, as a product over the genuinely present rank slots. -/
theorem mk_finiteAdmittedProfile_le (x : N) (hm : ℵ₀ ≤ D.entry x)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ) :
    Cardinal.mk (FiniteAdmittedProfile D B x) ≤ D.entry x := by
  let f (p : FiniteAdmittedProfile D B x) : ∀ r : profileSlots D x, finiteBankOf D B x r.val :=
    fun r => ⟨p.val r.val r.property.1 r.property.2,p.property r.val r.property.1 r.property.2⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    funext r h1 h2
    exact congrArg (fun y : finiteBankOf D B x r => y.val) (congrFun h ⟨r,h1,h2⟩)
  refine (Cardinal.mk_le_of_injective hf).trans (mk_pi_le_finite_budget hm
    (profileSlots_finite D hSup x) (fun r => ?_))
  exact ((B.atEntry (occupiedEntry D x)).atRank r.val).count

variable (i : N → I) (b : I → Cardinal.{u})

def FiniteEntryCopies (j : I) : Set D.RawCopies :=
  {x | i x.1 = j ∧ FiniteAdmitted D B x}

/-- Counting names and their full admissible lists together still costs
m_b. The unlisted single copy is already the empty product. -/
theorem mk_finiteEntryCopies_le (he : ∀ x, D.entry x = b (i x))
    (hN : ∀ j, Cardinal.mk {x : N | D.entry x ≤ b j} ≤ b j)
    (hm : ∀ j, ℵ₀ ≤ b j)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ) (j : I) :
    Cardinal.mk (FiniteEntryCopies D B i j) ≤ b j := by
  let J := {x : N // i x = j}
  let f (z : FiniteEntryCopies D B i j) : Σ x : J, FiniteAdmittedProfile D B x.val :=
    ⟨⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : Σ x : J, FiniteAdmittedProfile D B x.val =>
      (⟨z.1.val,z.2.val⟩ : D.RawCopies)) h
  have hJ : Cardinal.mk J ≤ b j :=
    (Cardinal.mk_subtype_le_of_subset (p := fun x => i x = j)
      (q := fun x => D.entry x ≤ b j) fun x hx => ((he x).trans (congrArg b hx)).le).trans (hN j)
  have hZ (x : J) : Cardinal.mk (FiniteAdmittedProfile D B x.val) ≤ b j := by
    have hb : D.entry x.val = b j := (he x.val).trans (congrArg b x.property)
    have hh := mk_finiteAdmittedProfile_le D B x.val (hb.symm ▸ hm j) hSup
    exact hh.trans_eq hb
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_sigma]
  exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' hJ (ciSup_le' hZ))).trans_eq
    (Cardinal.mul_eq_self (hm j))


variable (A : IndependentMenu (fun j => ExactBottomPool D (b j)) b)

/-- Re-index a bottom menu by the actual named entry. The witness used to
decode an occupied entry does not affect the menu, because b is injective. -/
def indexedBottomChoice (he : ∀ z, D.entry z = b (i z))
    (a : OccupiedEntries D) : BottomChoice D a.val :=
  let z := Classical.choose a.property
  let hz := Classical.choose_spec a.property
  ((he z).symm.trans hz) ▸ A (i z)

theorem bottomChoice_cast_mem {a b : Cardinal.{u}} (h : a = b) (A : BottomChoice D a)
    (s : ExactBottomPool D b) :
    s ∈ (h ▸ A : BottomChoice D b).val ↔
      cast (congrArg (fun r : Cardinal.{u} => (ExactBottomPool D r : Type u)) h.symm) s ∈ A.val := by
  subst b
  rfl

theorem indexedBottomChoice_mem (he : ∀ z, D.entry z = b (i z)) (hI : Function.Injective b)
    (a : OccupiedEntries D) (j : I) (ha : b j = a.val) (s : ExactBottomPool D a.val) :
    s ∈ (indexedBottomChoice D i b A he a).val ↔ cast (congrArg (fun r : Cardinal.{u} => (ExactBottomPool D r : Type u)) ha.symm) s ∈ (A j).val := by
  let z := Classical.choose a.property
  have hz : D.entry z = a.val := Classical.choose_spec a.property
  have hj : i z = j := hI (((he z).symm.trans hz).trans ha.symm)
  subst j
  change _ ∈ ((((he z).symm.trans hz)) ▸ A (i z) : BottomChoice D a.val).val ↔ _
  exact bottomChoice_cast_mem D ((he z).symm.trans hz) (A (i z)) s

def indexedFiniteBanks (he : ∀ z, D.entry z = b (i z))
    (hθ : ℵ₀ ≤ θ) (hθb : ∀ j, θ ≤ b j) (hbκ : ∀ j, b j < κ)
    (hN : ∀ j, Cardinal.mk {z : N | D.entry z ≤ b j} ≤ b j)
    (hSup : (⨆ j : ULift.{u} ℕ, ladderCard θ j.down) = κ) :
    FiniteBanks D where
  menu a := indexedBottomChoice D i b A he a
  atEntry a := by
    let z := Classical.choose a.property
    have hz : D.entry z = a.val := Classical.choose_spec a.property
    have ha : b (i z) = a.val := (he z).symm.trans hz
    exact buildFiniteEntryCatalogue D a.val (indexedBottomChoice D i b A he a) hθ
      (ha ▸ hθb (i z)) (ha ▸ hbκ (i z)) (ha ▸ hN (i z)) hSup

end
#print axioms mk_finiteEntryCopies_le
#print axioms indexedFiniteBanks
end IU.ValencyUpper

