import MBV.FilLocalStep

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

/-- A single choice of complete list label per ordinary name. -/
structure Chosen (d : Data H θ i) (used : W → B) where
  A : R → Row P W i
  rule : ∀ r, d.Step used r (fun s _ => A s) (A r)
  pick : W → V → B
  total : Functional pick
  canon : ∀ x j, pick x j ≤ d.v.canonical j
  read : ∀ x j r n, pick x j ⊓ d.v.table j r n = pick x j ⊓ (A r).val x n

theorem choose_lists (d : Data H θ i) (used : W → B)
    (deg : ∀ x, upperDegree ((H.induced used).bit x) (S (H.val x)) = ⊤) :
    Nonempty (Chosen d used) := by
  obtain ⟨A,rule⟩ := d.plan used deg
  have funs (x : W) : Functional (fun r => (A r).val x) :=
    ⟨fun r => (A r).property.1 x,fun r => (A r).property.2 x⟩
  choose pick total ds canon read using fun x => d.v.cover _ (funs x)
  exact ⟨A,rule,pick,⟨total,ds⟩,canon,read⟩

namespace Chosen

variable {d : Data H θ i} {used : W → PosetRO P} (L : Chosen d used)
variable {x y : W} {j l : Label i} {c : PosetRO P}

/-- Restricting a Boolean equality to any smaller piece. -/
theorem shrink {a b c e : B} (hc : c ≤ e) (h : e ⊓ a = e ⊓ b) :
    c ⊓ a = c ⊓ b := by
  rw [← inf_eq_left.mpr hc,inf_assoc,h,← inf_assoc,inf_eq_left.mpr hc]

theorem row (hj : c ≤ L.pick x j) (r : R) (n : V) :
    c ⊓ d.v.table j r n = c ⊓ (L.A r).val x n :=
  shrink hj (L.read x j r n)

theorem valid (x : W) (j : V) : L.pick x j ≤ d.valid x j := by
  refine le_inf (L.canon x j) (matches_iff.mpr ?_)
  intro r hr n
  rw [L.read,(L.rule r).inactive x hr]

theorem common (r : R) (hx : H.node x = i) (hy : H.node y = i)
    (bx : bound θ H x ≤ entry r)
    (hj : c ≤ L.pick x j) (hl : c ≤ L.pick y l) (he : c ≤ (H.induced used).bit x y) :
    c ≤ d.common r j y l := by
  refine le_inf (hl.trans (L.valid y l)) (matches_iff.mpr ?_)
  rintro s ⟨hs,by'⟩ n
  rw [L.row hj,L.row hl]
  exact shrink he ((L.rule s).agree x y hx (bx.trans hs) hy by' n).symm

theorem plain (r : R) (hx : H.node x = i) (bx : bound θ H x ≤ entry r)
    (hj : c ≤ L.pick x j) (he : c ≤ (H.induced used).bit x y) :
    c ≤ d.menu r j (y,none) := by
  calc
    c = c ⊓ (⨆ n, (L.A r).val x n) := by rw [(L.A r).property.1,inf_top_eq]
    _ ≤ _ := by
      rw [inf_iSup_eq]
      apply iSup_mono
      intro n
      exact le_inf ((L.row hj r n).ge.trans inf_le_right)
        ((inf_le_inf he le_rfl).trans ((L.rule r).plain x y hx bx n))

/-- A prefix computed during the recursion is exactly the corresponding
restriction of the chosen complete label, on their common piece. -/
theorem earlier (r : R) (by' : bound θ H y < entry r) (t : V)
    (hl : c ≤ L.pick y l)
    (ht : c ≤ d.identifies r (fun s _ => L.A s) y t) :
    c ≤ d.address r y l (some t) := by
  simp only [Data.address,ite_eq_left by']
  refine le_inf (ht.trans inf_le_left) (matches_iff.mpr ?_)
  intro s _ n
  have h := matches_iff.mp (ht.trans inf_le_right) s trivial n
  by_cases hs : entry s < entry r
  · simp only [Data.initial,dite_eq_left hs] at h
    rw [ite_eq_left hs,L.row hl]
    exact h
  simp only [Data.initial,dite_eq_right hs] at h
  rw [ite_eq_right hs]
  exact h

theorem address (r : R) (hx : H.node x = i) (hy : H.node y = i)
    (bx : bound θ H x ≤ entry r)
    (hj : c ≤ L.pick x j) (hl : c ≤ L.pick y l) (he : c ≤ (H.induced used).bit x y) :
    c ≤ ⨆ o, d.menu r j (y,o) ⊓ d.address r y l o := by
  rcases lt_or_ge (bound θ H y) (entry r) with h|h
  · calc
      c = c ⊓ (⨆ n, (L.A r).val x n) := by rw [(L.A r).property.1,inf_top_eq]
      _ ≤ _ := by
        rw [inf_iSup_eq]
        apply iSup_le
        intro n
        have e := (inf_le_inf he (le_refl ((L.A r).val x n))).trans
          ((L.rule r).second x y hx bx hy h n)
        apply (le_inf le_rfl e).trans
        rw [inf_iSup_eq]
        apply iSup_le
        intro t
        apply le_iSup_of_le (some t)
        refine le_inf (le_iSup_of_le n ?_) (L.earlier r h t
          (inf_le_left.trans (inf_le_left.trans hl)) (inf_le_right.trans inf_le_right))
        exact le_inf (inf_le_left.trans ((L.row hj r n).ge.trans inf_le_right))
          (inf_le_right.trans inf_le_left)
  · exact le_iSup_of_le none (le_inf (L.plain r hx bx hj he)
      (by simp only [Data.address,ite_eq_left h,le_top]))

theorem previous (hx : H.node x = i) (hy : H.lvl y < entry i)
    (hj : c ≤ L.pick x j) (he : c ≤ (H.induced used).bit x y) :
    c ≤ d.allow x j (y,none) := by
  unfold Data.allow
  split
  · next h =>
      let r := d.first x h
      have hm := L.plain r hx (d.first_eq x h).ge hj he
      apply le_iSup_of_le (y,none)
      simp only [Data.witness,and_true,ite_eq_left hy]
      exact le_inf (le_inf hm hm) le_top
  exact le_top

theorem same (hx : H.node x = i) (hy : H.node y = i)
    (hj : c ≤ L.pick x j) (hl : c ≤ L.pick y l) (he : c ≤ (H.induced used).bit x y) :
    c ≤ d.allow x j (y,some l) := by
  unfold Data.allow
  split
  · next h =>
      let r := d.first x h
      have bx : bound θ H x ≤ entry r := (d.first_eq x h).ge
      have hm := L.plain r hx bx hj he
      have eq := L.common r hx hy bx hj hl he
      apply (le_inf le_rfl (L.address r hx hy bx hj hl he)).trans
      rw [inf_iSup_eq]
      apply iSup_le
      intro o
      apply le_iSup_of_le (y,o)
      simp only [Data.witness,ite_eq_left hy]
      exact le_inf (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans hm))
        (le_inf (inf_le_left.trans eq) (inf_le_right.trans inf_le_right))
  exact le_top

theorem bottom (low : H.val x < θ) (j : V) (y : W) (o : Option V) :
    L.pick x j ⊓ d.allow x j (y,o) ≤ used y := by
  have h := max_lt d.lt (low.trans d.lt)
  let r := d.first x h
  have eq : entry r = θ := (d.first_eq x h).trans (max_eq_left low.le)
  unfold Data.allow
  rw [dite_eq_left h]
  apply (inf_le_inf le_rfl (d.plain_member r j (y,o))).trans
  change L.pick x j ⊓ (⨆ n, d.v.table j r n ⊓ (d.bank r).offer n (y,none)) ≤ used y
  rw [inf_iSup_eq]
  apply iSup_le
  intro n
  rw [← inf_assoc,L.read]
  exact (inf_le_inf inf_le_right le_rfl).trans
    ((L.rule r).exactBottom eq x y (d.first_eq x h).ge n)
end Chosen

#print axioms Chosen
#print axioms choose_lists
#print axioms Chosen.shrink
#print axioms Chosen.row
#print axioms Chosen.valid
#print axioms Chosen.common
#print axioms Chosen.plain
#print axioms Chosen.earlier
#print axioms Chosen.address
#print axioms Chosen.previous
#print axioms Chosen.same
#print axioms Chosen.bottom
end MixedBV.LocalLists
end
