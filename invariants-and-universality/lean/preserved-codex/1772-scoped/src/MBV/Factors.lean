import MixedAscent
import MixedDescent
import MixedHistory
import MixedProductPower
import MixedHead

/-! All proofs in this namespace are uniform in an *already supplied*
family of orders. No site selection, iteration or preparation is defined
here. The preorder on the product is the original pointwise order. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum MixedNames

/-- Forgetful data on an input order. The chosen dense presentation
is used only in ground closure arguments. -/
structure Factor (ν : Cardinal.{u}) where
  carrier : Type u
  inst : Preorder carrier
  size : #carrier = succ (succ ν)
  D : carrier → Prop
  dense : ∀ x, ∃ y : Subtype D, y.val ≤ x
  denseClosed : ClosedBelow ν (Subtype D)
  outer : DeltaCount.ChainCondition (succ (succ ν)) (@SparseNames.Compatible carrier inst)
  middle : @Protects carrier (DeltaCount.Stage (succ ν)) inst _ ν

attribute [instance] Factor.inst

theorem Factor.nonempty {ν : Cardinal.{u}} (q : Factor ν) : Nonempty q.carrier :=
  mk_ne_zero_iff.1 (q.size.trans_ne (succ_ne_zero _))

variable {κ θ : Cardinal.{u}} {A : GroundScale κ θ}
    {S : Set (Index κ)} {d : ∀ i, Factor (A.ν i)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

abbrev ProductOrder {A : GroundScale κ θ} (D : ∀ i, Factor (A.ν i)) :=
  (i : Index κ) → (D i).carrier

/-- Only isolated block inputs. In particular no claims about the full
product or its initial products are fields. -/
structure Mixed (A : GroundScale κ θ) (S : Set (Index κ))
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (d : ∀ i, Factor (A.ν i)) : Prop where
  newSubsets : ∀ i, Separated (d i).carrier (A.ν i).ord.ToType (succ (succ (A.ν i)))
  stopLower : ∀ i ∈ S, ∀ (J : Type u), #J < succ (succ (A.ν i)) →
    ∀ p : (d i).carrier, ¬BelowBooleanCover (ordLabel (succ (A.ν i)).ord) J p
  continueUpper : ∀ i ∉ S, ∀ p : (d i).carrier,
    BelowBooleanCover (ordLabel (succ (A.ν i)).ord) PUnit.{u+1} p

theorem product_protects (hκ : κ.IsSingular)
    (g : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (d : ∀ i, Factor (A.ν i)) {ρ ψ : Cardinal.{u}} (hψ : ψ.IsRegular) (hρ : ρ < ψ) :
    Protects (ProductOrder d) (DeltaCount.Stage ψ) ρ :=
  groundScale_allSource_protects_of_middle hκ A (fun i => (d i).carrier) (fun i => (d i).D)
    (fun i => (d i).dense) (fun i => (d i).denseClosed)
    (fun i => (d i).size) (fun i => (d i).outer) g (fun i => (d i).middle) hψ hρ

theorem isolated_equivalence (hκ : κ.IsSingular) (d : ∀ i, Factor (A.ν i))
    (g : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (i : Index κ) (J : Type u) (p : ProductOrder d) :
    BelowBooleanCover (ordLabel (succ (A.ν i)).ord) J p ↔
      BelowBooleanCover (ordLabel (succ (A.ν i)).ord) J (p i) := by
  obtain ⟨hs,_,hp,_⟩ := MixedSupport.earlier_exponents hκ A
    (fun i => (d i).carrier) (fun i => (d i).size) g i
  apply (MixedSupport.factored_head_cover_iff hκ A (fun i => (d i).carrier)
    (fun i => (d i).D) (fun i => (d i).dense) (fun i => (d i).denseClosed)
    (fun i => (d i).size) g (fun i => (d i).outer) i J p).trans
  exact ⟨MixedDescent.successor_descent (d i).D (d i).dense (d i).denseClosed hs
    (A.regular i).aleph0_le hp _,MixedAscent.successor_ascent (d i).D
      (d i).dense (d i).denseClosed hs (A.regular i).aleph0_le hp ((fun j : Iio i => p j),p i)⟩

theorem Mixed.negative (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (i : Index κ) (hi : i ∈ S) {J : Type u} (hJ : #J < succ (succ (A.ν i)))
    (p : ProductOrder d) : ¬BelowBooleanCover (ordLabel (succ (A.ν i)).ord) J p :=
  fun H => h.stopLower i hi J hJ (p i) ((isolated_equivalence hκ d gch i J p).mp H)

theorem Mixed.positive (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (r : Cardinal.{u}) (hr : ℵ₀ ≤ r) (hoff : ∀ i ∈ S, succ (A.ν i) ≠ r)
    (p : ProductOrder d) : BelowBooleanCover (ordLabel r.ord) PUnit.{u+1} p := by
  classical
  by_cases hsite : ∃ i, succ (A.ν i) = r
  · obtain ⟨i,rfl⟩ := hsite
    exact (isolated_equivalence hκ d gch i _ p).mpr
      (h.continueUpper i (fun hi => hoff i hi rfl) (p i))
  let L := ordLabel r.ord
  let V := r.ord.ToType
  let T := {k : Cardinal.{u} | ∃ J : Type u, #J = k ∧ BelowBooleanCover L J p}
  have hone : sInf T = 1 := unrestricted_product_one hκ A (fun i => (d i).carrier)
    (fun i => (d i).D) (fun i => (d i).dense) (fun i => (d i).denseClosed)
    (fun i => (d i).size) gch (fun i => (d i).outer) hr (not_exists.mp hsite) p
  have ht : T.Nonempty := by
    let G := BooleanSimpleGraph (PosetRO (ProductOrder d)) V
    refine ⟨#G,G,rfl,id,fun F q _ => ⟨q,le_rfl,F,(fun x => check (L x)),?_⟩⟩
    exact localNamedEmbedding_check L (ordLabel_inj _) q F F (Function.Embedding.refl V)
      (fun _ _ => rfl)
  obtain ⟨J,hJ,H,hH⟩ := csInf_mem ht
  obtain ⟨e⟩ := Cardinal.eq.mp ((hJ.trans hone).trans (show #PUnit.{u+1} = 1 from mk_punit).symm)
  refine ⟨H ∘ e.symm,fun F q hq => ?_⟩
  obtain ⟨t,ht',j,z,hz⟩ := hH F q hq
  exact ⟨t,ht',e j,z,by rw [Function.comp_apply,e.symm_apply_apply]; exact hz⟩
end MixedBV
