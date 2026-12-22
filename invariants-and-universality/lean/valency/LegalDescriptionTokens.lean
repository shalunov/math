module

public import PrintedSharedLift

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {N : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ)

/-- Ordinary name tokens are available through this entry. A prefix token
is available exactly when its name belongs to this entry and each lower
bag belongs to its corresponding already-built catalogue. -/
def TokenLegalStep (b : Cardinal.{u}) (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → Set (SmallSubset (D.Token s) s.value)) :
    D.TokenStep r (fun s _ => D.Token s) → Prop
  | Sum.inl z => D.entry z ≤ b
  | Sum.inr p => D.entry p.1.val = b ∧ ∀ s, p.2 s ∈ low s.val s.property.2

def LegalToken (b : Cardinal.{u}) (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → Set (SmallSubset (D.Token s) s.value)) : Set (D.Token r) :=
  {t | TokenLegalStep D b r low (D.tokenEquiv r t)}

theorem nameToken_legal (b : Cardinal.{u}) (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → Set (SmallSubset (D.Token s) s.value))
    (z : N) : D.nameToken r z ∈ LegalToken D b r low ↔ D.entry z ≤ b := by
  change TokenLegalStep D b r low (D.tokenEquiv r ((D.tokenEquiv r).symm (Sum.inl z))) ↔ _
  exact (Iff.of_eq (congrArg (TokenLegalStep D b r low)
    ((D.tokenEquiv r).apply_symm_apply (Sum.inl z)))).trans Iff.rfl

theorem requestPrefix_legal {V : Type u} {G : SimpleGraph V} (e : G ↪g D.graph)
    (b : Cardinal.{u}) (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → Set (SmallSubset (D.Token s) s.value))
    (past : ∀ s : DegreeCode κ, s.value < r.value → GuestBagsAt D e s)
    (x : V) (hg : D.g (e x) < r.value) (he : r.value < D.entry (e x))
    (hb : D.entry (e x) = b)
    (hPast : ∀ s : D.PrefixSlots (e x) r,
      past s.val s.property.2 x s.property.1 (s.property.2.trans he) ∈ low s.val s.property.2) :
    requestPrefix D e r past x hg he ∈ LegalToken D b r low := by
  change TokenLegalStep D b r low (D.tokenEquiv r ((D.tokenEquiv r).symm
    (Sum.inr ⟨⟨e x,hg⟩,fun s => past s.val s.property.2 x s.property.1 (s.property.2.trans he)⟩)))
  exact (congrArg (TokenLegalStep D b r low) ((D.tokenEquiv r).apply_symm_apply _)).mpr ⟨hb,hPast⟩

/-- A product of ≤θ types of cardinal ≤m has cardinal ≤m whenever
m^θ=m. The index type may be empty. -/
theorem mk_pi_le_fixed_power {J : Type u} {Y : J → Type u} {m θ : Cardinal.{u}}
    (hm : ℵ₀ ≤ m) (hJ : Cardinal.mk J ≤ θ) (hY : ∀ i, Cardinal.mk (Y i) ≤ m)
    (hp : m ^ θ = m) : Cardinal.mk (∀ i, Y i) ≤ m := by
  have hu : Cardinal.mk (∀ i, Y i) ≤ m ^ Cardinal.mk J := by
    rw [Cardinal.mk_pi,← Cardinal.prod_const']
    exact Cardinal.prod_le_prod _ _ hY
  exact (hu.trans (Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hm).ne' hJ)).trans_eq hp

/-- The literal allowed token universe has size ≤m: at most m original
names, and at most m choices of a name and its admissible lower prefix. -/
theorem mk_legalToken_le (b : Cardinal.{u}) (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → Set (SmallSubset (D.Token s) s.value))
    (m : Cardinal.{u}) (hm : ℵ₀ ≤ m)
    (hN : Cardinal.mk {z : N | D.entry z ≤ b} ≤ m)
    (hRank : Cardinal.mk (DegreeCode κ) ≤ θ) (hp : m ^ θ = m)
    (hLow : ∀ s h, Cardinal.mk (low s h) ≤ m) :
    Cardinal.mk (LegalToken D b r low) ≤ m := by
  let Z := {z : {z : N // D.g z < r.value} // D.entry z.val = b}
  let Y (z : Z) := ∀ s : D.PrefixSlots z.val.val r, low s.val s.property.2
  let W := {z : N // D.entry z ≤ b} ⊕ (Σ z : Z, Y z)
  let f : W → LegalToken D b r low := fun q => match q with
    | Sum.inl z => ⟨D.nameToken r z.val,(nameToken_legal D b r low z.val).mpr z.property⟩
    | Sum.inr ⟨z,h⟩ =>
      ⟨(D.tokenEquiv r).symm (Sum.inr ⟨z.val,fun s => (h s).val⟩),by
        change TokenLegalStep D b r low (D.tokenEquiv r ((D.tokenEquiv r).symm
            (Sum.inr ⟨z.val,fun s => (h s).val⟩)))
        exact (congrArg (TokenLegalStep D b r low) ((D.tokenEquiv r).apply_symm_apply _)).mpr
          ⟨z.property,fun s => (h s).property⟩⟩
  have hf : Function.Surjective f := by
    intro t
    have ht := t.property
    change TokenLegalStep D b r low (D.tokenEquiv r t.val) at ht
    cases h : D.tokenEquiv r t.val with
    | inl z =>
      rw [h] at ht
      change D.entry z ≤ b at ht
      refine ⟨Sum.inl ⟨z,ht⟩,Subtype.ext ?_⟩
      exact (congrArg (D.tokenEquiv r).symm h.symm).trans ((D.tokenEquiv r).symm_apply_apply t.val)
    | inr p =>
      rcases p with ⟨z,av⟩
      rw [h] at ht
      change D.entry z.val = b ∧ ∀ s, av s ∈ low s.val s.property.2 at ht
      refine ⟨Sum.inr ⟨⟨z,ht.1⟩,fun s => ⟨av s,ht.2 s⟩⟩,Subtype.ext ?_⟩
      exact (congrArg (D.tokenEquiv r).symm h.symm).trans ((D.tokenEquiv r).symm_apply_apply t.val)
  have hZ : Cardinal.mk Z ≤ m := by
    let f (z : Z) : {z : N // D.entry z ≤ b} := ⟨z.val.val,z.property.le⟩
    exact (Cardinal.mk_le_of_injective (f := f) (fun _ _ h => Subtype.ext (Subtype.ext
      (congrArg (fun z : {z : N // D.entry z ≤ b} => z.val) h)))).trans hN
  have hY (z : Z) : Cardinal.mk (Y z) ≤ m :=
    mk_pi_le_fixed_power hm ((Cardinal.mk_subtype_le _).trans hRank)
      (fun s => hLow s.val s.property.2) hp
  have hSigma : Cardinal.mk (Σ z : Z, Y z) ≤ m := by
    rw [Cardinal.mk_sigma]
    exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' hZ (ciSup_le' hY))).trans_eq
      (Cardinal.mul_eq_self hm)
  refine (Cardinal.mk_le_of_surjective hf).trans ?_
  change Cardinal.mk ({z : N // D.entry z ≤ b} ⊕ (Σ z : Z, Y z)) ≤ m
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hN hSigma).trans_eq (Cardinal.add_eq_self hm)

end

#print axioms mk_legalToken_le
end IU.ValencyUpper

