import MBV.FilLocalActive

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

variable {used : W → PosetRO P} {r : Rank θ i}
local notation "D" => active H i θ used r

namespace Requests
variable (C : Shells (H.induced used) (active H i θ used r) (entry r))
    (pref : W → Label i → PosetRO P)

def request (x : W) (q : T) : B :=
  match q.2 with
  | none => C.shell x q.1
  | some t =>
    if bound θ H q.1 < entry r then C.part x q.1 ⊓ pref q.1 t else ⊥

theorem part_le (x y : W) : C.part x y ≤ C.shell x y := by
  rw [C.exactShell]
  exact le_sup_left

theorem shell_used (x y : W) : C.shell x y ≤ used y := by
  rw [C.exactShell]
  apply sup_le
  · apply (C.live x y).trans
    unfold active
    split
    · exact le_rfl
    exact bot_le
  · exact iSup_le fun _ => inf_le_right.trans (inf_le_left.trans inf_le_right)

theorem shell_through (x y : W) (hy : ¬H.lvl y ≤ entry i) : C.shell x y = ⊥ := by
  rw [C.exactShell]
  apply bot_unique
  apply sup_le
  · apply (C.live x y).trans
    have no : H.node y ≠ i := fun h => hy (congrArg entry h).le
    simp [active,no]
  · apply iSup_le
    intro z
    by_cases hz : H.node z = i ∧ bound θ H z ≤ entry r
    · have lt : H.lvl z < H.lvl y := (congrArg entry hz.1).trans_lt (lt_of_not_ge hy)
      have le : H.val z < H.lvl y :=
        ((le_max_right _ _).trans hz.2).trans_lt (r.property.2.1.trans (lt_of_not_ge hy))
      exact (inf_le_right.trans inf_le_right).trans_eq (H.high z y lt le)
    · apply (inf_le_left.trans (C.live x z)).trans
      simp only [active,ite_eq_right hz,le_refl]

theorem support (x : W) (q : T) (out : q ∉ alphabet H θ i r) :
    request C pref x q = ⊥ := by
  obtain ⟨y,_|t⟩ := q
  · exact shell_through C x y (fun h => out ⟨h,by simp⟩)
  change (if bound θ H y < entry r then C.part x y ⊓ pref y t else ⊥) = ⊥
  split
  · next h =>
      have no : H.node y ≠ i := fun e =>
        out ⟨(congrArg entry e).le,fun _ => ⟨e,h⟩⟩
      apply bot_unique
      apply (inf_le_left.trans (C.live x y)).trans
      simp [active,no]
  · rfl

theorem small (fp : Functional pref) (x : W) : ShortMenu (entry r) (request C pref x) := by
  let A (y : W) (q : T) := if y = q.1 then request C pref x q else ⊥
  refine tagged (aleph0_le_aleph _) (C.small x) _ (fun q => q.2.isSome) A ?_ ?_ ?_
  · intro q
    apply le_antisymm
    · apply iSup_le
      intro y
      unfold A
      split
      · exact le_rfl
      exact bot_le
    exact le_iSup_of_le q.1 (by simp [A])
  · rintro y ⟨z,_|l⟩
    · by_cases h : y = z
      · subst y
        simp [A,request]
      simp [A,h]
    · by_cases h : y = z
      · subst y
        simp only [A,request,ite_eq_left rfl]
        split
        · exact inf_le_left.trans (part_le C _ _)
        exact bot_le
      simp [A,h]
  · rintro y ⟨z,a⟩ ⟨w,t⟩ eq ne
    by_cases h : y = z
    swap
    · simp [A,h]
    subst z
    by_cases h : y = w
    swap
    · simp [A,h]
    subst w
    cases a <;> cases t <;> simp at eq ne
    rename_i l m
    by_cases low : bound θ H y < entry r
    · simp only [A,request,ite_eq_left low]
      exact (fp.2 y l m ne).mono inf_le_right inf_le_right
    simp only [A,request,ite_eq_right low]
    exact disjoint_bot_left

theorem plain (x y : W) (hx : H.node x = i) (bx : bound θ H x ≤ entry r) :
    (H.induced used).bit x y ≤ request C pref x (y,none) := by
  change (H.induced used).bit x y ≤ C.shell x y
  rw [C.exactShell]
  apply le_sup_of_le_right
  apply le_iSup_of_le x
  apply le_inf _ le_rfl
  apply le_trans _ (C.root x)
  simp only [active,ite_eq_left (And.intro hx bx)]
  exact inf_le_left.trans inf_le_left

section Adjacent
variable {x y : W} (hx : H.node x = i) (bx : bound θ H x ≤ entry r)
    (hy : H.node y = i) (by' : bound θ H y ≤ entry r)
include hx bx hy by'

theorem shared (z : W) :
    (H.induced used).bit x y ⊓ C.part x z = (H.induced used).bit x y ⊓ C.part y z := by
  have h : D x ⊓ D y ⊓ (H.induced used).bit x y = (H.induced used).bit x y := by
    rw [inf_eq_right]
    simp only [active,ite_eq_left (And.intro hx bx),ite_eq_left (And.intro hy by')]
    exact inf_le_left
  have e := C.same x y z
  dsimp only at e
  rw [h] at e
  exact e

theorem neighbor : (H.induced used).bit x y ≤ C.part x y := by
  have h : (H.induced used).bit x y ≤ C.part y y := by
    apply le_trans _ (C.root y)
    simp only [active,ite_eq_left (And.intro hy by')]
    exact inf_le_left.trans inf_le_right
  exact (inf_eq_left.mpr h).ge.trans ((shared C hx bx hy by' y).ge.trans inf_le_right)

theorem consistent (q : T) :
    (H.induced used).bit x y ⊓ request C pref x q = (H.induced used).bit x y ⊓ request C pref y q := by
  obtain ⟨z,_|t⟩ := q
  · change (H.induced used).bit x y ⊓ C.shell x z = (H.induced used).bit x y ⊓ C.shell y z
    rw [C.exactShell,C.exactShell,inf_sup_left,inf_sup_left,shared C hx bx hy by' z,
      inf_iSup_eq,inf_iSup_eq]
    congr 1
    apply iSup_congr
    intro w
    rw [← inf_assoc,← inf_assoc,shared C hx bx hy by' w]
  · by_cases h : bound θ H z < entry r
    · simp only [request,ite_eq_left h,← inf_assoc,shared C hx bx hy by' z]
    simp only [request,ite_eq_right h]

end Adjacent
end Requests

#print axioms Requests.request
#print axioms Requests.part_le
#print axioms Requests.shell_used
#print axioms Requests.shell_through
#print axioms Requests.support
#print axioms Requests.small
#print axioms Requests.plain
#print axioms Requests.shared
#print axioms Requests.neighbor
#print axioms Requests.consistent
end MixedBV.LocalLists
end
