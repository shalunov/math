import MBV.BpDecode
import MBV.BpBlocks
import MBV.BpStar
import MBV.BpCut
import MBV.BpTest

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Bip
local notation "S" => DeltaCount.Stage
local notation "L" => ordLabel ρ.ord
variable {I : Type u}

/-- Simultaneously decode from the one actual root image. The anchor
choices for different coordinates are names on the same root piece. -/
theorem paired_tuple (hr : ρ.IsSingular) (l : Levels ρ) (b : I → Cardinal.{u})
    (hi : ∀ i, ℵ₀ ≤ b i) (lt : ∀ i, b i < ρ) (hw : ∀ i, #I ≤ b i)
    (cof : ∀ t < ρ, ∃ i, t < b i)
    {J : Type u} (H : J → BooleanSimpleGraph B V) :
    ∃ D : J × V → ∀ i, BooleanSimpleGraph B (S (b i)),
      ∀ G : ∀ i, BooleanSimpleGraph B (S (b i)),
      ∃ X : BooleanSimpleGraph B V, Capped l X ∧ Nonempty (BipLayout X) ∧ ∃ root : V,
        ∀ j (p : P) (f : V → V → B), ValMapAt (condition p) X (H j) f →
        ∃ q ≤ p, ∃ v : V, condition q ≤ f root v ∧
          ∃ g : ∀ i, S (b i) → S (b i) → B,
          ∀ i, MapAt (condition q) (G i) (D (j,v) i) (g i) := by
  choose D read using fun (a : J × V) i => coordinate b i (hi i) (H a.1) a.2
  refine ⟨D,?_⟩
  intro G
  obtain ⟨X,cap,test,⟨R⟩⟩ := bip_blocks hr l b hi lt hw cof G
  refine ⟨X,cap,test,R.root,?_⟩
  intro j p f hf
  obtain ⟨q,hq,v,hv⟩ := condition_choose (hf.1.total R.root)
  exact ⟨q,hq,v,hv,Classical.axiomOfChoice fun i =>
    read (j,v) i G X R q f (hf.shrink (condition_mono hq)) hv⟩

def MatrixMiss (P : Type u) [Preorder P] (l : Levels ρ) : Prop :=
  ∀ J : Type u, #J ≤ ρ → ∀ H : J → BooleanSimpleGraph (PosetRO P) V,
    ∃ X, Capped l X ∧ Nonempty (BipLayout X) ∧
      ∀ j (p : P) f, ¬ValMapAt (condition p) X (H j) f

def Miss (P : Type u) [Preorder P] (l : Levels ρ) : Prop :=
  ∀ J : Type u, #J ≤ ρ → ∀ Y : J → Name (PosetRO P),
    ∃ X, Guest l X ⊤ ∧ ∀ j (p : P), GraphAt L (condition p) (Y j) →
      ∀ E, ¬ValEmbeddingAt L (condition p) X (Y j) E

theorem MatrixMiss.names {l : Levels ρ} (m : MatrixMiss P l) : Miss P l := by
  intro J hj Y
  choose H he using fun j => receiver_matrix (ρ := ρ) (Y j)
  obtain ⟨X,cap,test,avoid⟩ := m J hj H
  refine ⟨X.readGraph L,guest_read cap test,?_⟩
  intro j p hY E hE
  have read (x y : V) : condition p ⊓ X.bit x y =
      condition p ⊓ mem (pair (check (L x)) (check (L y))) (X.readGraph L) := by
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]
  exact avoid j p _ (ValEmbeddingAt.to_map_on (ordLabel_inj _) read (he j _ hY) hE)

/-- The original selected-successor diagonal is applied to J × Stage ρ,
including every possible image of the distinguished right anchor. -/
theorem cofinal_miss {κ : Cardinal.{u}} {A : GroundScale κ 0} {s : Set (Index κ)}
    (hr : ρ.IsSingular) (bad : BadCofinal A s ρ)
    (diag : Diagonal A s P ρ) (l : Levels ρ) : Miss P l := by
  apply MatrixMiss.names
  intro J hJ H
  let T := {i // i ∈ s ∧ succ (A.ν i) < ρ}
  let b (i : T) := succ (A.ν i.val)
  have width (i : T) : #T ≤ b i :=
    ((mk_subtype_le _).trans_eq (mk_ord_toType _)).trans ((A.width i.val).le.trans (le_succ _))
  have inf (i : T) : ℵ₀ ≤ b i := (A.regular i.val).aleph0_le.trans (le_succ _)
  have cof : ∀ a < ρ, ∃ i, a < b i := by
    intro a ha
    obtain ⟨i,h,lo,hi⟩ := bad a ha
    exact ⟨⟨i,h,hi⟩,lo⟩
  have size : #(J × V) ≤ ρ := by
    simp only [mk_prod,Cardinal.lift_id,show #V = ρ from mk_ord_toType _]
    exact (mul_le_mul' hJ le_rfl).trans_eq (Cardinal.mul_eq_self hr.aleph0_le)
  obtain ⟨D,read⟩ := paired_tuple hr l b inf (fun i => i.property.2) width cof H
  obtain ⟨G,avoid⟩ := diag (J × V) size D
  obtain ⟨X,hX,test,_,force⟩ := read G
  refine ⟨X,hX,test,?_⟩
  intro j p f hf
  obtain ⟨q,_,v,_,g,hg⟩ := force j p f hf
  obtain ⟨k,hk⟩ := avoid (j,v)
  exact hk q (g k) (hg k)

/-- At an aleph fixed point lift the original, actually omitted palette
to the anchored double cover. No hypothesis about selected failures. -/
theorem fixed_miss (hp : RegularProtection P) (hr : ρ.IsSingular)
    (fix : ℵ_ ρ.ord = ρ) {θ : Cardinal.{u}} (lo : ρ.ord.cof < θ) (hi : θ < ρ)
    (l : Levels ρ) : Miss P l := by
  apply MatrixMiss.names
  intro J hJ H
  obtain ⟨b,inj,above,lt⟩ := above_cut_palette hr fix hi
  have inf : ℵ₀ ≤ ρ.ord.cof := Ordinal.aleph0_le_cof_iff.mpr
    (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hr.aleph0_le))
  have large (k) := (lo.trans (above k)).le
  obtain ⟨a,skip⟩ := omit_root_palettes hp hr (fun k => inf.trans (large k)) inj hJ H
  obtain ⟨X,cap,test,⟨R⟩⟩ := bip_star hr l b large lt a
  exact ⟨X,cap,test,fun j p _ hf => (condition_le_iff p ⊥).mp (R.miss (skip j) hf).le⟩

#check paired_tuple
#print Miss
#print axioms paired_tuple
#print axioms MatrixMiss.names
#print axioms cofinal_miss
#print axioms fixed_miss
end Bip
end MixedBV
end
