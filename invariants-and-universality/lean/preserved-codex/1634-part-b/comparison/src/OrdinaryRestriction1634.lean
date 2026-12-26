import Restriction1634

/-! Distinguish ordinary binary decoding, with unrestricted maps, from
subtable containment. For infinite κ and ν ≤ κ the two Boolean truth
values coincide, without a ground counting assumption on the algebra. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal IU1631 IU1632 EastonGround
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {ν κ : Cardinal.{u}}

def ordinaryRestriction (κ ν : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : B :=
  ⨆ H : Color κ → Color κ → B, ⨅ a : Color κ → Color ν → B,
    ⨆ f : Color κ → Index B (Color κ), ⨆ g : Color ν → Index B (Color κ),
      ⨅ i, ⨅ j, same (cell H (f i) (g j)) (a i j)

/-- Tag each piece of a partition without changing its Boolean mass. -/
def tagged (e : Color κ × Color κ ≃ Color κ) (i : Color κ)
    (a : Index B (Color κ)) : Index B (Color κ) :=
  a.mix (fun k => pureColor B (e (i,k)))

theorem tagged_at (e : Color κ × Color κ ≃ Color κ) (i : Color κ)
    (a : Index B (Color κ)) (k : Color κ) : a.piece k ≤ (tagged e i a).piece (e (i,k)) := by
  refine le_iSup_of_le k ?_
  rw [pureColor_at,inf_top_eq]

theorem tagged_off (e : Color κ × Color κ ≃ Color κ) {i j : Color κ} (h : i ≠ j)
    (a : Index B (Color κ)) (k : Color κ) : (tagged e i a).piece (e (j,k)) = ⊥ := by
  apply bot_unique
  exact iSup_le fun l => inf_le_right.trans (pure_away B
    (fun he => h (Prod.mk.inj (e.injective he)).1)).le

theorem tagged_on (e : Color κ × Color κ ≃ Color κ) (i : Color κ)
    (a : Index B (Color κ)) (k : Color κ) : (tagged e i a).piece (e (i,k)) = a.piece k := by
  refine le_antisymm (iSup_le fun l => ?_) (tagged_at _ _ _ _)
  rcases eq_or_ne l k with rfl | h
  · exact inf_le_left
  · exact inf_le_right.trans ((pure_away B
      (fun he => h (Prod.mk.inj (e.injective he)).2)).le.trans bot_le)

theorem tagged_separated {I : Type u} (e : Color κ × Color κ ≃ Color κ)
    (d : I ↪ Color κ) (f : I → Index B (Color κ)) :
    separated (fun i => tagged e (d i) (f i)) = ⊤ := by
  refine top_unique (le_iInf fun i => le_iInf fun j => le_iInf fun h => ?_)
  have he : (tagged e (d i) (f i)).agree (tagged e (d j) (f j)) = ⊥ := by
    apply bot_unique
    refine iSup_le fun k => ?_
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective k
    rcases eq_or_ne (d i) a with rfl | hn
    · exact inf_le_right.trans (tagged_off e (fun eq => h (d.injective eq.symm)) _ _).le
    · exact inf_le_left.trans (tagged_off e hn _ _).le
  rw [he,compl_bot]

def taggedHost (e : Color κ × Color κ ≃ Color κ) (H : Color κ → Color κ → B)
    (i j : Color κ) := H (e.symm i).2 (e.symm j).2

theorem tagged_cell (e : Color κ × Color κ ≃ Color κ) (H : Color κ → Color κ → B)
    (i j : Color κ) (x y : Index B (Color κ)) :
    cell (taggedHost e H) (tagged e i x) (tagged e j y) = cell H x y := by
  refine le_antisymm (iSup_le fun a => iSup_le fun b => ?_)
    (iSup_le fun a => iSup_le fun b => le_iSup_of_le (e (i,a)) (le_iSup_of_le (e (j,b)) ?_))
  · obtain ⟨⟨k,r⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨l,s⟩,rfl⟩ := e.surjective b
    rcases eq_or_ne i k with rfl | hk
    · rcases eq_or_ne j l with rfl | hl
      · refine le_iSup_of_le r (le_iSup_of_le s ?_)
        simp only [tagged_on,taggedHost,Equiv.symm_apply_apply,le_refl]
      · exact inf_le_left.trans (inf_le_right.trans ((tagged_off e hl y s).le.trans bot_le))
    · exact inf_le_left.trans (inf_le_left.trans ((tagged_off e hk x r).le.trans bot_le))
  · simp only [tagged_on,taggedHost,Equiv.symm_apply_apply,le_refl]

theorem restriction_eq (B : Type u) [CompleteBooleanAlgebra B] (hκ : ℵ₀ ≤ κ) (hνκ : ν ≤ κ) :
    ordinaryRestriction κ ν B = binaryRestriction κ ν B := by
  have h : #(Color κ × Color κ) = #(Color κ) := by
    rw [mk_prod,lift_id,mk_ord_toType,mul_eq_self hκ]
  obtain ⟨e⟩ := Cardinal.eq.mp h
  obtain ⟨d⟩ := (Cardinal.le_def (Color ν) (Color κ)).mp
    ((mk_ord_toType ν).trans_le (hνκ.trans_eq (mk_ord_toType κ).symm))
  refine le_antisymm (iSup_le fun H => le_iSup_of_le (taggedHost e H) (le_iInf fun a => ?_))
    (iSup_mono fun H => iInf_mono fun a => iSup_mono fun f => iSup_mono fun g => inf_le_right)
  refine (iInf_le _ a).trans (iSup_le fun f => iSup_le fun g =>
    le_iSup_of_le (fun i => tagged e i (f i)) (le_iSup_of_le (fun j => tagged e (d j) (g j))
      (le_inf (le_inf (le_top.trans (tagged_separated e (Function.Embedding.refl _) f).ge)
        (le_top.trans (tagged_separated e d g).ge)) ?_)))
  simp only [tagged_cell,le_refl]

end IU1634.Borel
#print axioms IU1634.Borel.restriction_eq
