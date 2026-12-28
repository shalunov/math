import IU11121RowsFiniteBarrier
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}

theorem credit_ceil (sc : Scale V.toSets Φ N) {k n m c : Iℕ V}
    (cr : Creature V.toSets κ Φ N k.val n.val g P)
    (sp : Space V (arity V.toSets κ N k.val) F) (bf : FiniteSet V b)
    (ts : TicketSet V P b X) (lc : LocalCredit V κ Φ N g P X k m c) :
    c ≤ maskFactor k * (number V F * number V b) := by
  rcases lc with e|⟨s,Q,cq,_,_,_,test⟩
  · rw [e];exact ProductSpace.N.nonneg _
  have pf : V.sub P F := fun _ l => (sp _).mpr (cr.2.2.2.2.1 _ l).1
  have bd := weight_bound (finite_num V (arity_number sc κ k.num)) sp bf (ticket_sub ts pf) cq.2.2.1
  exact (test _ (mask_self sc cq)).trans (mul_le_mul_of_nonneg_left bd (ProductSpace.N.nonneg _))

def residualNorm (k n : Iℕ V) : Measured.Kind → Iℕ V
  | .random => k
  | .star => n

theorem absolute_credit (sc : Scale V.toSets Φ N) {k n : Iℕ V}
    (cr : Creature V.toSets κ Φ N k.val (n+1).val g P)
    (sp : Space V (arity V.toSets κ N k.val) F) (bf : FiniteSet V b) (bp : 0 < number V b)
    (ts : TicketSet V P b X) :
    ∃ c : Iℕ V, LocalCredit V κ Φ N g P X k (residualNorm k n κ) c ∧
      maskFactor k * weightBelow V X g ≤ c + 2*(number V F * number V b) := by
  cases κ with
  | random =>
    have kn : n+1 = k := ProductSpace.N.ext (cr.2.2.2.2.2.1 rfl).1
    rw [kn] at cr
    exact ⟨_,random_credit cr sp bf ts,le_add_of_nonneg_right (ProductSpace.N.nonneg _)⟩
  | star =>
    have dp : 0 < maskFactor k := exp_pos (two_positive V) _
    obtain ⟨r,de⟩ := internal_gap (ge_one dp)
    obtain ⟨c,lc,le⟩ := star_credit sc cr sp bf bp ts de
    have pf : V.sub P F := fun _ l => (sp _).mpr (cr.2.2.2.2.1 _ l).1
    have bd := weight_bound (finite_num V (arity_number sc .star k.num)) sp bf
      (ticket_sub ts pf) cr.2.2.1
    refine ⟨c,lc,?_⟩
    rw [de,add_mul,one_mul]
    exact (add_le_add bd le).trans_eq (by ring)

theorem factor_room (k : Iℕ V) : 8 * internalExp 2 k ≤ maskFactor k := by
  let x := internalExp (V:=V) 2 k
  let y := splitFactor k
  have xp : 0 < x := exp_pos (two_positive V) _
  have up := binary_mono (step_le.mpr (binary_dominates k))
  rw [exp_next] at up
  have lo : (2:Iℕ V) ≤ y := (show (2:Iℕ V) ≤ x*2 by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (ge_one xp) (two_positive V).le).trans up
  calc
    _ = 2*2*(x*2) := by ring
    _ ≤ 2*y*y := mul_le_mul (mul_le_mul_of_nonneg_left lo (two_positive V).le)
      up (ProductSpace.N.nonneg _) (ProductSpace.N.nonneg _)
    _ ≤ y+2*y*y := le_add_of_nonneg_left (ProductSpace.N.nonneg _)
    _ ≤ _ := mask_margin k

end
end IU11121.Spectra.FreshRows
