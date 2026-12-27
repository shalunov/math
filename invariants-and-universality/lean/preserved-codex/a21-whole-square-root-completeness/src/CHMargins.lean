import CHMasked

/-! The two discarded bands in a period have length H each.
Count them in an interval with arbitrary phase, including partial periods. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
open Finset
open scoped Classical

def interior (H G x : ℕ) := H ≤ x%G ∧ x%G < G-H
def edges (H G o t : ℕ) := univ.filter fun i : Fin t => ¬ interior H G (o+i.val)

theorem edge_count {G : ℕ} (hp : 0 < G) (H o t : ℕ) :
    (edges H G o t).card ≤ (t/G+2)*(2*H) := by
  let S := edges H G o t
  let x := fun i : S => o+i.val.val
  have hh (i : S) : ¬interior H G (x i) := (mem_filter.mp i.property).2
  have hm (i : S) : x i/G-o/G < t/G+2 := by
    have hx : x i < o+t := Nat.add_lt_add_left i.val.isLt _
    have h₁ := Nat.mod_add_div o G
    have h₂ := Nat.mod_add_div t G
    have hw : x i < (o/G+t/G+2)*G := by linarith [Nat.mod_lt o hp,Nat.mod_lt t hp]
    have := (Nat.div_lt_iff_lt_mul hp).mpr hw
    have hn := Nat.zero_le (t/G)
    omega
  let rem := fun i : S => if x i%G < H then x i%G else H+(G-1-x i%G)
  have hr (i : S) : rem i < 2*H := by
    have hi := hh i
    unfold interior at hi
    have := Nat.mod_lt (x i) hp
    unfold rem
    split <;> omega
  let f : S → Fin (t/G+2) × Fin (2*H) := fun i =>
    (⟨x i/G-o/G,hm i⟩,⟨rem i,hr i⟩)
  have hin : Injective f := by
    intro i j he
    have h₁ : x i/G-o/G = x j/G-o/G := congrArg Fin.val (Prod.mk.inj he).1
    have h₂ : rem i = rem j := congrArg Fin.val (Prod.mk.inj he).2
    have hi : o/G ≤ x i/G := Nat.div_le_div_right (Nat.le_add_right _ _)
    have hj : o/G ≤ x j/G := Nat.div_le_div_right (Nat.le_add_right _ _)
    have hx : x i/G = x j/G := by omega
    have hy : x i%G = x j%G := by
      have := Nat.mod_lt (x i) hp
      have := Nat.mod_lt (x j) hp
      unfold rem at h₂
      split at h₂ <;> split at h₂ <;> omega
    have hz := Nat.mod_add_div (x i) G
    rw [hx,hy,Nat.mod_add_div] at hz
    exact Subtype.ext (Fin.ext (Nat.add_left_cancel hz.symm))
  have hb := Fintype.card_le_of_injective f hin
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hb
  exact hb

theorem edge_fraction {H G t p : ℕ} (hp : 0 < G) (hg : G = p*(2*H))
    (hl : 2*G ≤ t) (o : ℕ) : p*(edges H G o t).card ≤ 2*t := by
  calc
    _ ≤ p*((t/G+2)*(2*H)) := Nat.mul_le_mul_left _ (edge_count hp H o t)
    _ = (t/G+2)*G := by rw [mul_left_comm,← hg]
    _ ≤ _ := by linarith [Nat.div_mul_le_self t G]

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

def unitLen (c : ℕ) := s.val*s.val*(B.L*c)
def period (c : ℕ) := B.F.grid.N*B.unitLen c
def edgeLen (c : ℕ) := B.F.grid.p*B.unitLen c

theorem period_eq (c : ℕ) : B.period c = B.F.grid.p*(2*B.edgeLen c) := by
  unfold period edgeLen Stage.N
  ring

theorem unitLen_pos {c : ℕ} (hc : 0 < c) : 0 < B.unitLen c :=
  Nat.mul_pos (Nat.mul_pos s.property s.property) (Nat.mul_pos B.Lpos hc)

theorem block_slot (z : B.Cell) :
    (B.block z).val = z.val % (B.F.grid.N * (s.val*s.val)) / (s.val*s.val) := by
  change z.val%B.strip%(B.F.grid.N*(s.val*s.val))/(s.val*s.val) = _
  rw [strip,Nat.mod_mod_of_dvd _ (dvd_mul_left _ B.F.groups.val)]

theorem middle_clock {c : ℕ} (hc : 0 < c) (x : ℕ) :
    B.F.grid.middle (B.block (B.clock c x)) ↔ interior (B.edgeLen c) (B.period c) x := by
  have hu := B.unitLen_pos hc
  have hb : (B.block (B.clock c x)).val = x%B.period c / B.unitLen c := by
    have hd : B.F.grid.N*(s.val*s.val) ∣ B.cells :=
      dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rw [B.block_slot,clock,Fin.val_mk,Nat.mod_mod_of_dvd _ hd,period,unitLen,
      ← Nat.mul_assoc B.F.grid.N (s.val*s.val),Nat.mul_comm (s.val*s.val) (B.L*c),← Nat.div_div_eq_div_mul _ (B.L*c),Nat.mod_mul_left_div_self,Nat.mod_mul_left_div_self,Nat.mod_mul_left_div_self]
  unfold Stage.middle interior
  rw [hb,period,edgeLen,← Nat.sub_mul,← Nat.le_div_iff_mul_le hu]
  conv_rhs => rhs; rw [← not_le, ← Nat.le_div_iff_mul_le hu,not_le]

end Bank

end ToralAbC.Nested.Channel
