import MBV.FilLocalShell

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 600000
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

abbrev Row (P W : Type u) [Preorder P] (i : CardTail ρ k true) :=
  {f : W → Label i → PosetRO P // Functional f}

abbrev Earlier (P W : Type u) [Preorder P] (r : R) :=
  ∀ s : R, entry s < entry r → Row P W i

namespace Data
variable (d : Data H θ i)
local notation "E" => Earlier P W

/-- Complete an initial segment with the default symbol. At this stage
only earlier rows are available in the recursion. -/
def initial (r : R) (A : E r) (y : W) (s : R) : V → B :=
  if h : entry s < entry r then (A s h).val y else d.pad

theorem initial_fun (r : R) (A : E r) (y : W) : Functional (d.initial r A y) := by
  constructor
  · intro s
    by_cases h : entry s < entry r
    · simp only [initial,dite_eq_left h]
      exact (A s h).property.1 y
    exact top_unique (le_iSup_of_le d.z (by simp [initial,h,pad]))
  · intro s j l ne
    by_cases h : entry s < entry r
    · simp only [initial,dite_eq_left h]
      exact (A s h).property.2 _ _ _ ne
    rcases eq_or_ne j d.z with he|he
    · subst j
      simp [initial,h,pad,ne.symm]
    simp [initial,h,pad,he]

def identifies (r : R) (A : E r) (y : W) (t : V) : B :=
  d.v.canonical t ⊓ matchRows (d.v.table t) (d.initial r A y) (fun _ => True)

structure Step (d : Data H θ i) (used : W → B) (r : R) (A : E r) (now : Row P W i) : Prop where
  inactive : ∀ x, entry r < bound θ H x → now.val x = d.pad
  agree : ∀ x y, H.node x = i → bound θ H x ≤ entry r →
    H.node y = i → bound θ H y ≤ entry r → ∀ n,
    (H.induced used).bit x y ⊓ now.val x n = (H.induced used).bit x y ⊓ now.val y n
  plain : ∀ x y, H.node x = i → bound θ H x ≤ entry r → ∀ n,
    (H.induced used).bit x y ⊓ now.val x n ≤ (d.bank r).offer n (y,none)
  second : ∀ x y, H.node x = i → bound θ H x ≤ entry r →
    H.node y = i → bound θ H y < entry r → ∀ n,
    (H.induced used).bit x y ⊓ now.val x n ≤
      ⨆ t, (d.bank r).offer n (y,some t) ⊓ d.identifies r A y t
  exactBottom : entry r = θ → ∀ x y, bound θ H x ≤ entry r → ∀ n,
    now.val x n ⊓ (d.bank r).offer n (y,none) ≤ used y

/-- One label for each component. The only request depending on the
earlier choices is the second-sort token of each member below this cut. -/
theorem step (used : W → B)
    (deg : ∀ x, upperDegree ((H.induced used).bit x) (S (H.val x)) = ⊤)
    (r : R) (A : E r) : ∃ now, d.Step used r A now := by
  obtain ⟨C⟩ := make_shells H i r used deg
  choose pref total single canon read using fun y =>
    d.v.cover _ (d.initial_fun r A y)
  have fp : Functional pref := ⟨total,single⟩
  have pre (y : W) (t : V) : pref y t ≤ d.identifies r A y t :=
    le_inf (canon y t) (matches_iff.mpr fun s _ n => read y t s n)
  let req := Requests.request C pref
  let M := d.bank r
  let now (x : W) := if bound θ H x ≤ entry r then M.select (req x) else d.pad
  have live (x : W) (h : bound θ H x ≤ entry r) : now x = M.select (req x) :=
    ite_eq_left h
  have f : Functional now := by
    constructor
    · intro x
      unfold now
      split
      · exact (leastRead_cover _).trans
          (M.full _ (Requests.small C pref fp x) (Requests.support C pref x))
      exact top_unique (le_iSup_of_le d.z (by simp [pad]))
    · intro x n m ne
      unfold now
      split
      · exact leastRead_disjoint _ ne
      rcases eq_or_ne n d.z with h|h
      · subst n
        simp [pad,ne.symm]
      simp [pad,h]
  refine ⟨⟨now,f⟩,?_⟩
  constructor
  · intro x h
    exact ite_eq_right h.not_ge
  · intro x y hx bx hy by' n
    dsimp only
    rw [live x bx,live y by']
    exact M.consistent (Requests.consistent C pref hx bx hy by') n
  · intro x y hx bx n
    dsimp only
    rw [live x bx,inf_comm]
    exact (inf_le_inf le_rfl (Requests.plain C pref x y hx bx)).trans
      ((M.chooses (req x) n).1 _)
  · intro x y hx bx hy by' n
    dsimp only
    rw [live x bx]
    let c := (H.induced used).bit x y
    let q := M.select (req x) n
    have member : c ≤ C.part x y := Requests.neighbor C hx bx hy by'.le
    calc
      c ⊓ q = c ⊓ q ⊓ (⨆ t, pref y t) := by rw [total,inf_top_eq]
      _ ≤ _ := by
        rw [inf_iSup_eq]
        apply iSup_mono
        intro t
        apply le_inf _ (inf_le_right.trans (pre y t))
        apply le_trans _ ((M.chooses (req x) n).1 (y,some t))
        apply le_inf (inf_le_left.trans inf_le_right)
        simp only [req,Requests.request,ite_eq_left by']
        exact inf_le_inf (inf_le_left.trans member) le_rfl
  · intro h x y bx n
    dsimp only
    rw [live x bx]
    exact ((M.chooses (req x) n).2 h (y,none)).trans (Requests.shell_used C x y)

theorem plan (used : W → B)
    (deg : ∀ x, upperDegree ((H.induced used).bit x) (S (H.val x)) = ⊤) :
    ∃ A : R → Row P W i, ∀ r, d.Step used r (fun s _ => A s) (A r) := by
  let wf : WellFounded (fun s r : R => entry s < entry r) :=
    InvImage.wf entry wellFounded_lt
  choose f hf using d.step used deg
  let A := wf.fix (C := fun _ => Row P W i) f
  refine ⟨A,fun r => ?_⟩
  have h : A r = f r (fun s _ => A s) := wf.fix_eq _ _
  exact h.symm ▸ hf r (fun s _ => A s)
end Data

#print axioms Row
#print axioms Earlier
#print axioms Data.initial
#print axioms Data.initial_fun
#print axioms Data.identifies
#print axioms Data.Step
#print axioms Data.step
#print axioms Data.plan
end MixedBV.LocalLists
end
