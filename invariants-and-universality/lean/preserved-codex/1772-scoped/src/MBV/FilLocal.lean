import MBV.FilLocalRead

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 450000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

namespace LocalLists
variable {P W : Type u} [Preorder P] {ρ k θ : Cardinal.{u}}
variable {H : FirstHost P ρ k W} {i : CardTail ρ k true}
local notation "B" => PosetRO P
local notation "V" => Label i

/-- Count neighbors in the full first sort of the bottom menu before any
agreement, prefix, or reciprocal tests from the other endpoint. -/
def Data.discardTest (d : Data H θ i) (x : W) (j : V) : B :=
  if low : H.val x < θ then
    let r := d.first x (max_lt d.lt (low.trans d.lt))
    upperDegree (fun y => d.menu r j (y,none) ⊓ H.graph.bit x y) (DeltaCount.Stage (H.val x))
  else ⊤

theorem Chosen.passes_discard {d : Data H θ i} {used : W → PosetRO P} (L : Chosen d used)
    (degree : ∀ x, upperDegree ((H.induced used).bit x) (DeltaCount.Stage (H.val x)) = ⊤)
    (x : W) (j : V) : used x ⊓ L.pick x j ≤ d.discardTest x j := by
  unfold Data.discardTest
  split
  · rename_i low
    have h := max_lt d.lt (low.trans d.lt)
    let r := d.first x h
    have eq : entry r = θ := (d.first_eq x h).trans (max_eq_left low.le)
    have inside (y : W) : L.pick x j ⊓ d.menu r j (y,none) ≤ used y := by
      unfold Data.menu
      rw [inf_iSup_eq]
      apply iSup_le
      intro n
      rw [← inf_assoc,L.read]
      exact (inf_le_inf inf_le_right le_rfl).trans
        ((L.rule r).exactBottom eq x y (d.first_eq x h).ge n)
    let T := DeltaCount.Stage (H.val x)
    let star (y : W) := d.menu r j (y,none) ⊓ H.graph.bit x y
    let t := ports ((H.induced used).bit x) T
    have cover (y : W) : used x ⊓ L.pick x j ⊓ star y ≤ ⨆ n, t.atSlot n y := by
      rw [t.exactList,degree,top_inf_eq]
      exact le_inf (le_inf (inf_le_left.trans inf_le_left)
        ((inf_le_inf inf_le_right inf_le_left).trans (inside y))) (inf_le_right.trans inf_le_right)
    exact le_iSup (fun a : LocalList star T => a.piece)
      ⟨used x ⊓ L.pick x j,t.atSlot,t.single,cover⟩
  exact le_top
end LocalLists

/-- Lists and adjacency tests for one entry. At each cut the common
label is selected once for the component together with its neighbors
and earlier prefixes. The bottom menu is exact. -/
theorem local_book {P W : Type u} [Preorder P] {ρ k : Cardinal.{u}} {α : Ordinal.{u}}
    (he : ℵ_ α = ρ) (hi : α.card + ℵ₀ < k)
    (mt : MenuTail P ρ (α.card + ℵ₀) k) (H : FirstHost P ρ k W) (i : CardTail ρ k true) :
    Nonempty (ListBook H (α.card + ℵ₀) i) := by
  obtain ⟨d⟩ := LocalLists.prepare he hi mt H i
  refine ⟨fun x j => d.valid x j ⊓ d.discardTest x j,d.allow,
    fun x _ high j l ne => (d.single x high j l ne).mono inf_le_left inf_le_left,
    fun x _ => d.small x,fun x _ => d.bottom x,?_⟩
  intro used degree
  obtain ⟨L⟩ := LocalLists.choose_lists d used degree
  refine ⟨L.pick,L.total,fun x _ j => le_inf (inf_le_right.trans (L.valid x j))
    (L.passes_discard degree x j),?_,?_,?_⟩
  · intro x hx j y hy
    exact L.previous hx hy inf_le_left inf_le_right
  · intro x hx j y hy l
    exact L.same hx hy (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right
  · intro x _ low j y o
    exact (inf_le_inf inf_le_right le_rfl).trans (L.bottom low j y o)

#print axioms LocalLists.Chosen.passes_discard
#check local_book
#print axioms local_book
end MixedBV
end
