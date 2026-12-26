import MixedSite
import MixedDisplays

/-! §17.7.2. Conditional receiver for the original §16.3.5 locked blocks.
The supplied scale, choices of ending, product and all Boolean numbers
refer to a single extension. The producer of LockedBlock is separate. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {κ : Cardinal.{u}}

/-- Include actual old cofinal graphs and rule out shorter arbitrary
cofinal graphs, even if their enumerations are not increasing. -/
def Cofinalities (P : Type u) [Preorder P] : Prop :=
  let R := PosetRO P
  (∀ a : Ordinal.{u}, (weakCofinalityDropTruth a : R) = ⊥) ∧
    ∀ a : Ordinal.{u},
      let U : Name R := check (ordPreset a)
      let J : Name R := check (ordPreset a.cof.ord)
      ∃ G : Name R, SetFormula.bankFunctionTruth U J G = ⊤ ∧
        totalGraphTruth U J G = ⊤ ∧ weakCofinalGraphTruth U J G = ⊤

structure Details (A : GroundScale κ 0) (S : Set (Index κ))
    (d : ∀ i, Factor (A.ν i)) : Prop where
  cofinalities : Cofinalities (ProductOrder d)
  product : ProductConclusions A S d
  functions : TailFunctions (ProductOrder d)
  roots : RootValencies A S (ProductOrder d)
  fixed : FixedValencies (ProductOrder d)
  tail : TailResults A S (ProductOrder d)
  bounded : BoundedValencies A S (ProductOrder d)
  valency : ValencySpectrum A S (ProductOrder d)
  bipartite : BipSpectrum A S (ProductOrder d)
  forestCases : ForestResults (ProductOrder d)
  forest : ForestSpectrum (ProductOrder d)

theorem compute_on_sites (hκ : κ.IsSingular) {A : GroundScale κ 0} {S : Set (Index κ)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}
    {d : ∀ i, Factor (A.ν i)} (s : OnSites A S gch d) :
    PrintedDisplays A S d ∧ Details A S d := by
  have h := s.mixed
  have pc := h.product_conclusions hκ
  have tf := tail_functions hκ d gch
  obtain ⟨root,fixed,tail,bounded,val,bip,fr,fs⟩ := singular_displays h hκ pc tf
  obtain ⟨_,weak,_,old⟩ := groundScale_preserves_strong_of_middle hκ A (fun i => (d i).carrier)
    (fun i => (d i).D) (fun i => (d i).dense) (fun i => (d i).denseClosed)
    (fun i => (d i).size) (fun i => (d i).outer) gch (fun i => (d i).middle)
  exact ⟨printed_displays pc val bip fs,⟨weak,old⟩,pc,tf,root,fixed,tail,bounded,val,bip,fr,fs⟩

/-- Start with the given cofinal sequence. The first index is specified
by its order property. Spacing uses the predecessor and nonzero-limit
clauses of Theorem 17.7.2. -/
theorem receive_prescribed
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hκ : κ.IsSingular) (ν : Index κ → Cardinal.{u})
    (reg : ∀ i, (ν i).IsRegular) (below : ∀ i, ν i < κ)
    (cof : ∀ b < κ, ∃ i, b < ν i)
    (first : ∀ i, (∀ j, i ≤ j) → κ.ord.cof < ν i)
    (space : Spacing ν) (S : Set (Index κ))
    (blocks : ∀ i, IU1635.LockedBlock (succ (ν i)) (succ (succ (ν i))) (ν i)) :
    ∃ A : GroundScale κ 0, A.ν = ν ∧ ∃ d, OnSites A S gch d ∧
      PrintedDisplays A S d ∧ Details A S d := by
  have width (i : Index κ) : κ.ord.cof < ν i := by
    let j := wellFounded_lt.min (univ : Set (Index κ)) ⟨i,trivial⟩
    have hj (k : Index κ) : j ≤ k := le_of_not_gt fun e =>
      wellFounded_lt.not_lt_min (univ : Set (Index κ)) (mem_univ k) e
    rcases (hj i).eq_or_lt with h|h
    · exact (first j hj).trans_eq (congrArg ν h)
    · exact (first j hj).trans ((lt_succ _).trans
        ((lt_succ _).trans (spacing_all_lt wellFounded_lt space h)))
  let A : GroundScale κ 0 :=
    ⟨ν,width,fun i => aleph0_pos.trans_le (reg i).aleph0_le,below,reg,cof,space⟩
  obtain ⟨d,s,_⟩ := on_sites A S gch blocks
  exact ⟨A,rfl,d,s,compute_on_sites hκ s⟩

/-- Applies the producer only at uncountable double-successor sites. -/
theorem receive_from_block
    (produce : ∀ Λ θ ν : Cardinal.{u}, ℵ₀ < ν → IU1635.Hyp Λ θ ν →
      IU1635.LockedBlock Λ θ ν)
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hκ : κ.IsSingular) (ν : Index κ → Cardinal.{u})
    (reg : ∀ i, (ν i).IsRegular) (below : ∀ i, ν i < κ)
    (cof : ∀ b < κ, ∃ i, b < ν i)
    (first : ∀ i, (∀ j, i ≤ j) → κ.ord.cof < ν i)
    (space : Spacing ν) (S : Set (Index κ)) :
    ∃ A : GroundScale κ 0, A.ν = ν ∧ ∃ d, OnSites A S gch d ∧
      PrintedDisplays A S d ∧ Details A S d := by
  have width (i : Index κ) : κ.ord.cof < ν i := by
    let j := wellFounded_lt.min (univ : Set (Index κ)) ⟨i,trivial⟩
    have hj (k : Index κ) : j ≤ k := le_of_not_gt fun e =>
      wellFounded_lt.not_lt_min (univ : Set (Index κ)) (mem_univ k) e
    rcases (hj i).eq_or_lt with h|h
    · exact (first j hj).trans_eq (congrArg ν h)
    · exact (first j hj).trans ((lt_succ _).trans
        ((lt_succ _).trans (spacing_all_lt wellFounded_lt space h)))
  have hδ : ℵ₀ ≤ κ.ord.cof :=
    Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hκ.aleph0_le))
  exact receive_prescribed gch hκ ν reg below cof first space S
    (fun i => produce _ _ _ (hδ.trans_lt (width i)) (block_hyp (reg i) gch))

#check receive_prescribed
#check receive_from_block
#print axioms receive_prescribed
#print axioms receive_from_block
end MixedBV
end
