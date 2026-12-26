import MBV.BdGate
import MBV.BdVerified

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
open scoped Classical
namespace Wood
variable {θ : Cardinal.{u}}
local notation "S" => DeltaCount.Stage
local notation "T" => S (succ θ)
local notation "D" => DegCode ρ
local notation "A" => S θ

variable {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)} {hr : ℵ₀ ≤ ρ}
    (lt : θ < ρ) (r : Rooted G) (O : OrderedStars G hr)
    (L : Layout ρ θ) (M : Bodies P ρ θ)
local notation "ok" => allow (hr := hr) L M

theorem high_evidence (i : V) (c : B) (v : V) (t : T)
    (h : c ⊓ ok i (.inr (v,t)) ≠ ⊥) :
    ∃ d : D, θ < degValue d ∧ slot (hr := hr) d v ∧ c ⊓ gate L M i d ≠ ⊥ := by
  by_contra no
  apply h
  rw [allow,inf_iSup_eq]
  exact bot_unique (iSup_le fun d =>
    (not_not.mp (fun ne => no ⟨d.val,d.property.1,d.property.2,ne⟩)).le)

theorem high_small (hi : ℵ₀ ≤ θ) (i : V) {c : B} {d : D} (hd : θ < degValue d)
    (g : c ≤ gate L M i d) :
    #{j | c ⊓ (host L ok).bit i j ≠ ⊥} ≤ degValue d := by
  have h := hi.trans hd.le
  let put (z : S (degValue d) × T) : Branch ρ θ := .inr (starPos hr d z.1,z.2)
  have sub : {b | c ⊓ ok i b ≠ ⊥} ⊆ range Sum.inl ∪ range put := by
    rintro (a|⟨v,t⟩) H
    · exact Or.inl ⟨a,rfl⟩
    obtain ⟨e,_,s,z⟩ := high_evidence (hr := hr) L M i c v t H
    have eq : e = d := by
      by_contra ne
      exact z (disjoint_iff.mp ((gate_disjoint L M i d e (Ne.symm ne)).mono_left g))
    subst e
    obtain ⟨k,rfl⟩ := s
    exact Or.inr ⟨(k,t),rfl⟩
  apply host_small L ok h i c
  apply (mk_le_mk_of_subset sub).trans
  apply (mk_union_le _ _).trans
  apply Cardinal.add_le_of_le h (mk_range_le.trans ((mk_ord_toType _).trans_le hd.le))
  apply mk_range_le.trans
  simp only [mk_prod,Cardinal.lift_id,mk_ord_toType]
  exact (mul_le_mul' le_rfl (succ_le_of_lt hd)).trans_eq ((mul_eq_max h h).trans (max_self _))

theorem host_capped (l : Levels ρ) (hi : ℵ₀ ≤ θ) (small : θ < ρ) :
    Capped l (host L ok) := by
  apply capped_local
  intro i p
  let F := {d : D // θ < degValue d}
  let Q : Option F → B
    | some d => gate L M i d.val
    | none => (⨆ d : F, gate L M i d.val)ᶜ
  have all : ⊤ ≤ ⨆ o, Q o := by
    apply (sup_compl_eq_top (x := ⨆ d : F, gate L M i d.val)).ge.trans
    exact sup_le (iSup_le fun d => le_iSup_of_le (some d) le_rfl) (le_iSup_of_le none le_rfl)
  obtain ⟨q,hq,_|d,cq⟩ := condition_choose (p := p) (le_top.trans all)
  · refine ⟨q,hq,lt_of_le_of_lt (host_small L ok hi i _ ?_) small⟩
    have sub : {b | condition q ⊓ ok i b ≠ ⊥} ⊆ range (Sum.inl : A → Branch ρ θ) := by
      rintro (a|⟨v,t⟩) H
      · exact ⟨a,rfl⟩
      obtain ⟨e,he,_,z⟩ := high_evidence (hr := hr) L M i _ v t H
      exact (z (disjoint_iff.mp ((le_compl_iff_disjoint_right.mp
        (show condition q ≤ (⨆ d : F, gate L M i d.val)ᶜ from cq)).mono_right
          (le_iSup_of_le (⟨e,he⟩ : F) le_rfl)))).elim
    exact (mk_le_mk_of_subset sub).trans (mk_range_le.trans_eq (mk_ord_toType _))
  exact ⟨q,hq,(high_small (hr := hr) L M hi i d.property cq).trans_lt (deg_lt hr d.val)⟩
#print axioms high_small
#print axioms host_capped
end Wood
end MixedBV
end
