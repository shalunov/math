module

public import CatalogueProfileAgreement

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {N I : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) (m : Cardinal.{u} → Cardinal.{u}) (B : EntryBanks D m)

def Admitted (x : D.RawCopies) : Prop :=
  ∀ r hGrow hEntry, x.2 r hGrow hEntry ∈ bankOf D m B x.1 r

abbrev AdmittedProfile (x : N) :=
  {p : D.Profile x // Admitted D m B ⟨x,p⟩}

def profileSlots (x : N) := {r : DegreeCode κ // D.g x ≤ r.value ∧ r.value < D.entry x}

/-- The actual complete admissible lists over one named point have at most
m_b choices, as a product over the genuinely present rank slots. -/
theorem mk_admittedProfile_le (x : N) (hm : ℵ₀ ≤ m (D.entry x))
    (hRank : Cardinal.mk (DegreeCode κ) ≤ θ) (hp : m (D.entry x) ^ θ = m (D.entry x)) :
    Cardinal.mk (AdmittedProfile D m B x) ≤ m (D.entry x) := by
  let f (p : AdmittedProfile D m B x) : ∀ r : profileSlots D x, bankOf D m B x r.val :=
    fun r => ⟨p.val r.val r.property.1 r.property.2,p.property r.val r.property.1 r.property.2⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    funext r h1 h2
    exact congrArg (fun y : bankOf D m B x r => y.val) (congrFun h ⟨r,h1,h2⟩)
  refine (Cardinal.mk_le_of_injective hf).trans (mk_pi_le_fixed_power hm
    ((Cardinal.mk_subtype_le _).trans hRank) (fun r => ?_) hp)
  exact ((B (occupiedEntry D x)).atRank r.val).count

variable (i : N → I) (b : I → Cardinal.{u})

def EntryCopies (j : I) : Set D.RawCopies :=
  {x | i x.1 = j ∧ Admitted D m B x}

/-- Counting names and their full admissible lists together still costs
m_b. The unlisted single copy is already the empty product. -/
theorem mk_entryCopies_le (he : ∀ x, D.entry x = b (i x))
    (hN : ∀ j, Cardinal.mk {x : N | D.entry x ≤ b j} ≤ m (b j))
    (hm : ∀ j, ℵ₀ ≤ m (b j)) (hRank : Cardinal.mk (DegreeCode κ) ≤ θ)
    (hp : ∀ j, m (b j) ^ θ = m (b j)) (j : I) :
    Cardinal.mk (EntryCopies D m B i j) ≤ m (b j) := by
  let J := {x : N // i x = j}
  let f (z : EntryCopies D m B i j) : Σ x : J, AdmittedProfile D m B x.val :=
    ⟨⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : Σ x : J, AdmittedProfile D m B x.val =>
      (⟨z.1.val,z.2.val⟩ : D.RawCopies)) h
  have hJ : Cardinal.mk J ≤ m (b j) :=
    (Cardinal.mk_subtype_le_of_subset (p := fun x => i x = j)
      (q := fun x => D.entry x ≤ b j) fun x hx => ((he x).trans (congrArg b hx)).le).trans (hN j)
  have hZ (x : J) : Cardinal.mk (AdmittedProfile D m B x.val) ≤ m (b j) := by
    have hb : D.entry x.val = b j := (he x.val).trans (congrArg b x.property)
    have hh := mk_admittedProfile_le D m B x.val (hb.symm ▸ hm j) hRank (hb.symm ▸ hp j)
    exact hh.trans_eq (congrArg m hb)
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_sigma]
  exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' hJ (ciSup_le' hZ))).trans_eq
    (Cardinal.mul_eq_self (hm j))

/-- The standard product family on ambient pools transfers to every family
of independently smaller pools; it does not count all set-valued choices. -/
theorem independent_menu_cover_of_card_le {X Y : I → Type u} {b : I → Cardinal.{u}} {q : Cardinal.{u}}
    (hxy : ∀ j, Cardinal.mk (X j) ≤ Cardinal.mk (Y j))
    (h : IndependentMenuCover Y b q) : IndependentMenuCover X b q := by
  classical
  let f (j : I) : X j ↪ Y j := Classical.choice ((Cardinal.le_def _ _).mp (hxy j))
  exact cofinalAt_of_coding (S := fun (s t : IndependentMenu Y b) => ∀ j, (s j).val ⊆ (t j).val)
    (fun s j => smallImage (f j) (s j)) (fun t j => smallPreimage (f j) (t j))
    (fun _s _t hst j x hx => hst j ⟨x,hx,rfl⟩) q h

end

#print axioms mk_entryCopies_le
#print axioms independent_menu_cover_of_card_le
end IU.ValencyUpper

