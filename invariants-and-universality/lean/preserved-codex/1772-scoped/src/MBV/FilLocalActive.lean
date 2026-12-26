import MBV.FilLocalLists

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 350000
noncomputable section
universe u
namespace MixedBV.LocalLists
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P W : Type u} [Preorder P] {ρ k θ b : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "S" => DeltaCount.Stage
variable {H : FirstHost P ρ k W} {i : CardTail ρ k true}
local notation "R" => Rank θ i
local notation "V" => Label i
local notation "T" => Token W i

def active (H : FirstHost P ρ k W) (i : CardTail ρ k true) (θ : Cardinal.{u})
    (used : W → B) (r : Rank θ i) (x : W) : B :=
  if H.node x = i ∧ bound θ H x ≤ entry r then used x else ⊥

/-- Enlarge each vertex's own enumeration to the current cut before
forming the component of vertices that have reached their first rank. -/
theorem make_shells (H : FirstHost P ρ k W) (i : CardTail ρ k true) (r : Rank θ i) (used : W → B)
    (deg : ∀ x, upperDegree ((H.induced used).bit x) (S (H.val x)) = ⊤) :
    Nonempty (Shells (H.induced used) (active H i θ used r) (entry r)) := by
  apply shells_exist (aleph0_le_aleph _)
  intro x
  unfold active
  split
  · next h =>
      have le : H.val x ≤ entry r := (le_max_right _ _).trans h.2
      obtain ⟨e⟩ := (Cardinal.le_def (S (H.val x)) (S (entry r))).mp
        ((mk_ord_toType _).trans_le (le.trans_eq (mk_ord_toType _).symm))
      apply (le_top.trans (deg x).ge).trans
      apply iSup_le
      intro L
      let f (n : S (entry r)) (y : W) := ⨆ t : {t // e t = n}, L.read t.val y
      have ds (n : S (entry r)) (y z : W) (ne : y ≠ z) : Disjoint (f n y) (f n z) := by
        unfold f
        rw [disjoint_iff_inf_le,iSup_inf_eq]
        apply iSup_le
        intro t
        rw [inf_iSup_eq]
        apply iSup_le
        intro s
        rw [e.injective (s.property.trans t.property.symm)]
        exact disjoint_iff_inf_le.mp (L.single _ _ _ ne)
      have cov (y : W) : L.piece ⊓ (H.induced used).bit x y ≤ ⨆ n, f n y := by
        apply (L.covers y).trans
        apply iSup_le
        intro t
        exact le_iSup_of_le (e t) (le_iSup_of_le (⟨t,rfl⟩ : {s // e s = e t}) le_rfl)
      exact le_iSup (fun a : LocalList ((H.induced used).bit x) (S (entry r)) => a.piece)
        ⟨L.piece,f,ds,cov⟩
  · exact bot_le


#print axioms active
#print axioms make_shells
end MixedBV.LocalLists
end
