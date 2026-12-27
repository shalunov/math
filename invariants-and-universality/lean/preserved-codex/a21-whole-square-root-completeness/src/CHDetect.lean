import CHReadable

/-! A whole cell detects exactly the selected new digit. Both the
inherited group tuple and the remaining bits are recovered. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

theorem pattern_inj {s N : ℕ} (hs : 2 ≤ s) (r q : Fin N)
    (he : ∀ z : Fin (span s N 1), pattern r z = pattern q z) : r = q := by
  by_contra hn
  have hp : 0 < span s N 1 := by unfold span; positivity
  let : NeZero (span s N 1) := ⟨hp.ne'⟩
  obtain ⟨z,hz⟩ := (joint (s:=s) (T:=1) hn).surj (⟨0,by omega⟩,⟨1,hs⟩)
  have hh := he z
  have ha := Prod.mk.inj hz
  rw [ha.1,ha.2] at hh
  exact Nat.zero_ne_one (congrArg Fin.val hh)

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

theorem digit_iff (j k : B.Out) (c : B.Cell) (i : B.Ix) :
    (∀ z, B.digit j c i z = B.digit k c i z) ↔ B.select j c i = B.select k c i := by
  constructor
  · intro he
    have hp (z : B.Time) := (split (prior n)).symm.injective (he z)
    have hl : lo (B.select j c i) = lo (B.select k c i) :=
      add_left_cancel (Prod.mk.inj (hp ⟨0,B.Lpos⟩)).1
    have hf : B.flipAt i (B.select j c i) = B.flipAt i (B.select k c i) := by
      simp only [flipAt,sign,hl]
    have hr : B.idAt j c i = B.idAt k c i := by
      apply pattern_inj ((by decide : 2 ≤ 4096).trans (big n))
      intro z
      obtain ⟨y,rfl⟩ := (toggle (n:=B.L) (B.flipAt i (B.select k c i))).surjective z
      have h := (Prod.mk.inj (hp y)).2
      unfold axis at h
      rw [hf] at h
      exact h
    exact (split (nextBound n)).injective (Prod.ext hl (B.id_fields hr).2.1)
  · intro he z
    simp only [digit,axis,idAt,offset,he]

theorem atom_iff (j k : B.Out) (c : B.Cell) :
    (∀ z, B.atom j c z = B.atom k c z) ↔ ∀ i, B.select j c i = B.select k c i := by
  constructor
  · intro he i
    exact (B.digit_iff j k c i).mp fun z =>
      congrFun (B.F.oldCode.symm.injective (he z)) i
  · intro he z
    exact congrArg B.F.oldCode.symm (funext fun i => (B.digit_iff j k c i).mpr (he i) z)

def witness (v : B.F.Block) : B.Cell :=
  B.cell ⟨0,Stage.blocks_pos⟩ ⟨0,B.F.groups.property⟩ v (⟨0,s.property⟩,⟨0,s.property⟩)

theorem block_witness (v : B.F.Block) : B.block (B.witness v) = v :=
  B.cell_block _ _ _ _

theorem central_iff (j k : B.Out) :
    (∀ c, B.F.grid.middle (B.block c) → ∀ z, B.atom j c z = B.atom k c z) ↔
      trim B.F.grid.wide j = trim B.F.grid.wide k := by
  constructor
  · intro he
    let w := B.witness B.F.grid.centerBlock
    have hm : B.F.grid.middle (B.block w) := by
      rw [block_witness]; exact B.F.grid.central_block
    funext i
    have h := (B.atom_iff j k w).mp (he w hm) i
    erw [select,select,B.F.grid.central_visible _ hm] at h
    exact h
  · intro he c hc
    apply (B.atom_iff j k c).mpr
    intro i
    erw [select,select,B.F.grid.central_visible _ hc]
    exact congrFun he i

theorem injective : Injective B.emit := by
  intro j k he
  have hh (c : B.Cell) := (B.atom_iff j k c).mp (fun z => by
    rw [← B.at_cell,← B.at_cell,he])
  have hc := (B.central_iff j k).mp (fun c _ => (B.atom_iff j k c).mpr (hh c))
  funext i
  by_cases hi : i.val < B.F.r+1
  · exact congrFun hc (⟨i.val,hi⟩ : B.Ix)
  · have h : i = Fin.last B.F.u := by
      apply Fin.ext
      rw [Fin.val_last]
      have := B.F.step
      omega
    have hm := hh (B.witness B.F.grid.firstBlock) B.lastIx
    erw [select,select,B.block_witness,lastIx,B.F.grid.margin_visible _ B.F.grid.first_out] at hm
    rw [h]; exact hm

end Bank

end ToralAbC.Nested.Channel
