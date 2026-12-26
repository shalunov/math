import MBV.Decode1772
import MBV.Mix1772

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P I : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ

/-- One tuple per possible root image. All its coordinate embeddings are valid
on the same condition q that fixed this image. This does not take a lower
bound of a sequence of decisions in the product. -/
theorem decode_tuple (b : I → Cardinal.{u})
    (hi : ∀ i, ℵ₀ ≤ b i) (hw : ∀ i, #I ≤ b i) (H : BooleanSimpleGraph B V) (v : V) :
    ∃ D : ∀ i, BooleanSimpleGraph B (DeltaCount.Stage (b i)),
      ∀ (G : ∀ j, BooleanSimpleGraph B (DeltaCount.Stage (b j)))
        (X : BooleanSimpleGraph B V) (R : RootFrame b G X), (∀ j x, R.leaf j x ≠ R.root) →
      ∀ (p : P) (f : V → V → B), ValMapAt (condition p) X H f →
      ∀ q ≤ p, condition q ≤ f R.root v →
      ∃ g : ∀ i, DeltaCount.Stage (b i) → DeltaCount.Stage (b i) → B,
        ∀ i, MapAt (condition q) (G i) (D i) (g i) := by
  choose D hD using fun i => decode_coordinate b i (hi i) (hw i) H v
  refine ⟨D,?_⟩
  intro G X R off p f hf q hq hv
  have coord (i : I) : ∃ g, MapAt (condition q) (G i) (D i) g := by
    apply map_on_dense
    intro r hr
    exact hD i G X R off p f hf r (hr.trans hq) ((condition_mono hr).trans hv)
  exact Classical.axiomOfChoice coord

/-- Decode a proposed list of hosts before choosing any tuple. A single
capped guest realizes each tuple request. An arbitrary receiving host need
not be capped and need not come with a distinguished root. -/
theorem root_image_decoder (hr : ρ.IsSingular) (l : Levels ρ)
    (b : I → Cardinal.{u}) (small : #I < ρ) (hi : ∀ i, ℵ₀ ≤ b i)
    (lt : ∀ i, b i < ρ) (hw : ∀ i, #I ≤ b i)
    {J : Type u} (H : J → BooleanSimpleGraph B V) :
    ∃ D : J × V → ∀ i, BooleanSimpleGraph B (DeltaCount.Stage (b i)),
      ∀ G : ∀ i, BooleanSimpleGraph B (DeltaCount.Stage (b i)),
      ∃ X : BooleanSimpleGraph B V, Capped l X ∧ ∃ root : V,
        ∀ j (p : P) (f : V → V → B), ValMapAt (condition p) X (H j) f →
        ∃ q ≤ p, ∃ v : V, condition q ≤ f root v ∧
          ∃ g : ∀ i, DeltaCount.Stage (b i) → DeltaCount.Stage (b i) → B,
          ∀ i, MapAt (condition q) (G i) (D (j,v) i) (g i) := by
  choose D hD using fun jv : J × V => decode_tuple b hi hw (H jv.1) jv.2
  refine ⟨D,?_⟩
  intro G
  obtain ⟨X,hX,R,off⟩ := root_guest hr l b small hi lt G
  refine ⟨X,hX,R.root,?_⟩
  intro j p f hf
  obtain ⟨q,hq,v,hv⟩ := condition_choose (D := f R.root) (hf.1.total R.root)
  exact ⟨q,hq,v,hv,hD (j,v) G X R off p f hf q hq hv⟩

variable {κ θ : Cardinal.{u}} {A : GroundScale κ θ} {S : Set (Index κ)}

/-- Feed the decoded list, including every possible root image, to the
already established diagonal in this same Boolean algebra. -/
theorem Diagonal.val_lower (diag : Diagonal A S P ρ) (hr : ρ.IsSingular)
    (bad : BadCofinal A S ρ) (l : Levels ρ) :
    ∀ J : Type u, #J ≤ ρ → ∀ H : J → BooleanSimpleGraph B V,
      ∃ G, Capped l G ∧ ∀ j (p : P) (f : V → V → B), ¬ValMapAt (condition p) G (H j) f := by
  intro J hJ H
  let T := {i // i ∈ S ∧ succ (A.ν i) < ρ}
  let b (i : T) := succ (A.ν i.val)
  have bound : #T ≤ κ.ord.cof := (mk_subtype_le _).trans_eq (mk_ord_toType _)
  have width (i : T) : #T ≤ b i := bound.trans ((A.width i.val).le.trans (le_succ _))
  have inf (i : T) : ℵ₀ ≤ b i := (A.regular i.val).aleph0_le.trans (le_succ _)
  obtain ⟨i,hi,_,hlt⟩ := bad 0 hr.pos
  have small : #T < ρ := (width ⟨i,hi,hlt⟩).trans_lt hlt
  have size : #(J × V) ≤ ρ := by
    simp only [mk_prod,Cardinal.lift_id,show #V = ρ from mk_ord_toType _]
    exact (mul_le_mul' hJ (le_refl ρ)).trans_eq ((mul_eq_max hr.aleph0_le hr.aleph0_le).trans
      (max_self ρ))
  obtain ⟨D,read⟩ := root_image_decoder hr l b small inf (fun i => i.property.2) width H
  obtain ⟨G,miss⟩ := diag (J × V) size D
  obtain ⟨X,hX,_,force⟩ := read G
  refine ⟨X,hX,?_⟩
  intro j p f hf
  obtain ⟨q,_,v,_,g,hg⟩ := force j p f hf
  obtain ⟨k,hk⟩ := miss (j,v)
  exact hk q (g k) (hg k)

#print axioms decode_tuple
#print axioms root_image_decoder
#print axioms Diagonal.val_lower
end MixedBV
end
