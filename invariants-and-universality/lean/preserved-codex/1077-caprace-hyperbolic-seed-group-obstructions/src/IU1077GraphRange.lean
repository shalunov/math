import IU1077PairedGraph
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

def gap (x y : Pt) : ℕ := Nat.find (connected x y)
variable {x y z o : Pt} {m n : ℕ}

theorem short (x y) : Steps x y (gap x y) := Nat.find_spec (connected x y)
theorem Steps.bound (p : Steps x y n) : gap x y ≤ n := Nat.find_min' (connected x y) p
theorem Nbr.bound (p : Nbr x y) : gap x y ≤ 1 := p.one.bound
@[simp] theorem zero (x : Pt) : gap x x = 0 := Nat.eq_zero_of_le_zero (Steps.nil x).bound
theorem eq_zero (h : gap x y = 0) : x = y := by
  have p := short x y
  rw [h] at p
  cases p
  rfl
theorem sym (x y) : gap x y = gap y x :=
  le_antisymm (short y x).rev.bound (short x y).rev.bound
theorem tri (x y z) : gap x z ≤ gap x y + gap y z := ((short x y).add (short y z)).bound
theorem Nbr.near (h : Nbr x y) (o) : gap o x ≤ gap o y+1 ∧ gap o y ≤ gap o x+1 :=
  ⟨(tri o y x).trans (Nat.add_le_add_left h.symm.bound _),
   (tri o x y).trans (Nat.add_le_add_left h.bound _)⟩
theorem peel (h : 0 < gap x y) : ∃ z, Nbr x z ∧ gap z y + 1 = gap x y := by
  generalize he : gap x y = k at h
  have p := short x y
  rw [he] at p
  cases p with
  | nil => omega
  | @cons _ v _ _ a b =>
    exact ⟨_,a,le_antisymm (Nat.succ_le_succ b.bound) (by
      have := a.bound
      have := tri x v y
      omega)⟩
theorem unit_edge (h : gap x y = 1) : Nbr x y := by
  obtain ⟨z,a,b⟩ := peel (by omega : 0 < gap x y)
  rwa [← eq_zero (by omega : gap z y = 0)]
theorem cut (h : m ≤ gap x y) : ∃ z, gap x z = m ∧ gap x z + gap z y = gap x y := by
  induction m generalizing x with
  | zero => exact ⟨x,zero _,by rw [zero,zero_add]⟩
  | succ m ih =>
    obtain ⟨v,a,e⟩ := peel (by omega : 0 < gap x y)
    obtain ⟨z,b,c⟩ := ih (x := v) (by omega)
    have := tri x z y
    have := tri x v z
    have := a.bound
    exact ⟨z,by omega,by omega⟩

open Route
def chartFlow (v : V) (g : E) := walk (realize_weight .a v g).choose 1
theorem flow_mul {v u} (p : Route v u) (g : E) :
    chartFlow u (g * weight p) = walk p g * chartFlow v g := by
  let q := (realize_weight .a v g).choose
  have hq : q.weight = g := (realize_weight .a v g).choose_spec
  have he := invariant ((equivalence (q := q ⬝ p)).mpr
    ((realize_weight .a u (g*weight p)).choose_spec.trans (by rw [weight,hq]))) 1
  rw [walk,one_mul,hq] at he
  exact he

theorem cf_shift {v : V} {g h : E} (e : g⁻¹*h ∈ v.K) :
    chartFlow v g = chartFlow v h := by
  have t := flow_mul (change v ⟨_,e⟩) g
  simpa only [weight,walk,one_mul,mul_inv_cancel_left] using t.symm

def flow : Pt → Equiv.Perm Record
  | .inl c => chartFlow .a c.out
  | .inr c => chartFlow .b c.out

@[simp] theorem fA (g) : flow (va g) = chartFlow .a g :=
  cf_shift (QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk g : E ⧸ V.a.K)))
@[simp] theorem fB (g) : flow (vb g) = chartFlow .b g :=
  cf_shift (QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk g : E ⧸ V.b.K)))

theorem flow_ab (g) : flow (vb g) = move (ab g) * flow (va g) := by
  rw [fA,fB]
  have e := flow_mul (go .ab) g
  rw [weight,mul_one] at e
  exact e
theorem flow_edge (d) : flow (base (J d)) = move d * flow (base d) := by
  cases d with
  | ab g => exact flow_ab g
  | ba g =>
    change flow (va g) = move (ba g) * flow (vb g)
    rw [flow_ab,← mul_assoc]
    change _ = (move (ab g))⁻¹ * move (ab g) * _
    rw [inv_mul_cancel,one_mul]
  | bb i c =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective c
    change flow (base (J (bb i (tag i g)))) = move (bb i (tag i g)) * flow (base (bb i (tag i g)))
    rw [Jbb,base_bb,base_bb,flow_ab,flow_ab,va_flip,← mul_assoc,face]

def recAt (o x : Pt) : Record := flow x ((flow o)⁻¹ Straight.start)
theorem based (o) : recAt o o = Straight.start := Equiv.apply_symm_apply _ _
theorem changeRay (o d) : recAt o (base (J d)) = move d (recAt o (base d)) := by
  unfold recAt; rw [flow_edge]; rfl

end
end IU1077.Cap.Development.Radial
