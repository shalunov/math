import IU11121RowsStarSplit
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

theorem random_credit {k : Iℕ V}
    (cr : Creature V.toSets .random Φ N k.val k.val g P)
    (sp : Space V V.one F) (bf : FiniteSet V b) (ts : TicketSet V P b X) :
    LocalCredit V .random Φ N g P X k k (maskFactor k * weightBelow V X g) := by
  rcases (ProductSpace.N.nonneg (weightBelow V X g)).eq_or_lt with eq|pos
  · exact .inl (by rw [← eq,mul_zero])
  have fg : FiniteSet V V.one := (1 : Iℕ V).finite
  have pf : V.sub P F := fun _ l => (sp _).mpr (cr.2.2.2.2.1 _ l).1
  obtain ⟨w,j,mw,sw,xw⟩ := ticket_witness ts (fin_sub (finite_space fg sp) pf) bf pos
  obtain ⟨Q,rd⟩ := V.cut P (push g (V.env X))
    (fun z => V.sub (z 1) (z 0) ∧ ∃ j, V.atPair (z 2) (z 0) j) (by sets16410)
  refine .inr ⟨g,Q,?_,fun _ h => h,fun _ l => ((rd _).mp l).1,rd,?_⟩
  · exact ⟨cr.1,cr.2.1,cr.2.2.1,nonempty_set ((rd _).mpr ⟨mw,sw,j,xw⟩),
      fun _ l => cr.2.2.2.2.1 _ ((rd _).mp l).1,cr.2.2.2.2.2.1,by simp⟩
  intro h check
  rw [check.2.2.1 rfl,(cr.2.2.2.2.2.1 rfl).2]

theorem random_split {k x : Iℕ V}
    (cr : Creature V.toSets .random Φ N k.val k.val g P)
    (sp : Space V V.one F) (bf : FiniteSet V b)
    (ts : TicketSet V P b X) (tt : TicketSet V P b Y)
    (cover : x ≤ weightBelow V X g + weightBelow V Y g) :
    ∃ c u : Iℕ V, LocalCredit V .random Φ N g P X k k c ∧
      LocalCredit V .random Φ N g P Y k k u ∧ maskFactor k * x ≤ c+u := by
  refine ⟨_,_,random_credit cr sp bf ts,random_credit cr sp bf tt,?_⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left cover (ProductSpace.N.nonneg _)

theorem measured_split (sc : Scale V.toSets Φ N) {k n x : Iℕ V}
    (cr : Creature V.toSets κ Φ N k.val (n+1).val g P)
    (sp : Space V (arity V.toSets κ N k.val) F) (bf : FiniteSet V b) (bp : 0 < number V b)
    (ts : TicketSet V P b X) (tt : TicketSet V P b Y)
    (enough : number V F * number V b ≤ splitFactor k * x)
    (cover : x ≤ weightBelow V X g + weightBelow V Y g) :
    ∃ m c u : Iℕ V, n ≤ m ∧ m ≤ n+1 ∧
      LocalCredit V κ Φ N g P X k m c ∧ LocalCredit V κ Φ N g P Y k m u ∧
      splitFactor k * (maskFactor k * x) ≤ splitFactor k * (c+u) + maskFactor k * x := by
  cases κ with
  | star =>
    obtain ⟨c,u,lc,lu,h⟩ := star_split sc cr sp bf bp ts tt enough cover
    exact ⟨n,c,u,le_rfl,(plus_incr _ ProductSpace.N.one_pos).le,lc,lu,h⟩
  | random =>
    have kn : n+1 = k := ProductSpace.N.ext (cr.2.2.2.2.2.1 rfl).1
    rw [kn] at cr
    obtain ⟨c,u,lc,lu,h⟩ := random_split cr sp bf ts tt cover
    refine ⟨k,c,u,(plus_incr _ ProductSpace.N.one_pos).le.trans kn.le,kn.symm.le,lc,lu,?_⟩
    exact (mul_le_mul_of_nonneg_left h (ProductSpace.N.nonneg _)).trans
      (le_add_of_nonneg_right (ProductSpace.N.nonneg _))

end
end IU11121.Spectra.FreshRows
