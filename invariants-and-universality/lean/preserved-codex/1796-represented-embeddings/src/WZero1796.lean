import WComparison1796

/-! The separated quotient of the free-word presentation. Each class is an
actual name for a subset of the ground labels, with Boolean membership the
zero-distance relation. Operations glue even when the pieces overlap. -/
noncomputable section
namespace FixedCardinal.SectionHost.ZeroQuot
open EastonBV EastonBV.Name IU1632 Ascent
universe u
variable (V : Field.{u})

def rel (a c : Free.{u}) := ⨅ i, near V i (a⁻¹ * c)
def cls (a : Free.{u}) := bank (rel V a)

variable {V} {a c d e : Free.{u}} {b : C.{u}} {x y : W.{u}}

theorem near_inv (V : Field.{u}) (i : Label.{u}) (a : Free.{u}) :
    near V i a⁻¹ = near V i a := by
  unfold near
  congr 1
  funext z
  change (‖ev V z (-a.toAdd)‖ < _) = _
  rw [map_neg,norm_neg]

theorem rr (b : C.{u}) (V : Field.{u}) (a : Free.{u}) : b ≤ rel V a a := by
  refine le_iInf fun i => ?_
  rw [inv_mul_cancel,near_one]
  exact le_top

theorem rs (h : b ≤ rel V a c) : b ≤ rel V c a := by
  refine le_iInf fun i => ?_
  rw [← near_inv,mul_inv_rev,inv_inv]
  exact h.trans (iInf_le _ _)

theorem rt (h : b ≤ rel V a c) (g : b ≤ rel V c d) : b ≤ rel V a d := by
  refine le_iInf fun i => ?_
  obtain ⟨j,hj⟩ := near_refine V i
  have w := (le_inf ((rs h).trans (iInf_le _ j)) (g.trans (iInf_le _ j))).trans
    (hj (c⁻¹ * a) (c⁻¹ * d))
  rwa [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at w

theorem rn (h : b ≤ rel V a c) : b ≤ rel V a⁻¹ c⁻¹ := by
  simpa only [rel,inv_inv,mul_comm a] using rs h

theorem shift (h : b ≤ rel V a c) (d : Free.{u}) : b ≤ rel V (d*a) (d*c) := by
  simpa only [rel,mul_inv_rev,mul_assoc,inv_mul_cancel_left] using h

theorem rm (h : b ≤ rel V a c) (g : b ≤ rel V d e) : b ≤ rel V (a*d) (c*e) := by
  rw [mul_comm a]
  exact rt (shift h d) (by rw [mul_comm d]; exact shift g c)

theorem encode (h : b ≤ rel V a c) : b ≤ beq (cls V a) (cls V c) := by
  apply ext_le <;> intro w <;> rw [cls,cls,loc,loc,inf_iSup_eq] <;>
    refine iSup_mono fun d => le_inf ?_ (inf_le_right.trans inf_le_right)
  · exact rt (rs (inf_le_left.trans h)) (inf_le_right.trans inf_le_left)
  · exact rt (inf_le_left.trans h) (inf_le_right.trans inf_le_left)

theorem decode (h : b ≤ beq (cls V a) (cls V c)) : b ≤ rel V a c := by
  rw [← get c (rel V a)]
  exact (le_inf (Ascent.flip h) ((rr b V c).trans_eq (get c (rel V c)).symm)).trans
    (mem_congr_set inf_le_left)

theorem glue {A : Type u} (f : A → C.{u}) (v : A → W.{u})
    (h : ∀ i j, f i ⊓ f j ≤ beq (v i) (v j)) (i : A) :
    f i ≤ beq (mix f v) (v i) := by
  apply ext_le
  · intro w
    rw [mem_mix,inf_iSup_eq]
    refine iSup_le fun j => ?_
    rw [← inf_assoc]
    exact (inf_le_inf_right _ (Ascent.flip (h i j))).trans (mem_congr_set ((beq_iff _ _).le.trans inf_le_left))
  · intro w
    rw [mem_mix]
    exact le_iSup (fun j => f j ⊓ mem w (v j)) i

def neg (V : Field.{u}) (x : W.{u}) :=
  mix (fun a => beq x (cls V a)) (fun a => cls V a⁻¹)
def times (V : Field.{u}) (x y : W.{u}) :=
  mix (fun i : Free.{u} × Free.{u} => beq x (cls V i.1) ⊓ beq y (cls V i.2))
    (fun i => cls V (i.1 * i.2))

theorem neg_eq (h : b ≤ beq x (cls V a)) : b ≤ beq (neg V x) (cls V a⁻¹) :=
  h.trans (glue (fun i => beq x (cls V i)) (fun i => cls V i⁻¹)
    (fun _ _ => encode (rn (decode (comp (Ascent.flip inf_le_left) inf_le_right)))) a)

theorem mul_eq (h : b ≤ beq x (cls V a)) (g : b ≤ beq y (cls V c)) :
    b ≤ beq (times V x y) (cls V (a*c)) := by
  apply (le_inf h g).trans
  refine glue (fun i : Free.{u} × Free.{u} => beq x (cls V i.1) ⊓ beq y (cls V i.2))
    (fun i => cls V (i.1 * i.2)) ?_ (a,c)
  intro i j
  apply encode
  apply rm
  · apply decode
    exact comp (y := x) (Ascent.flip (inf_le_left.trans inf_le_left))
      (inf_le_right.trans inf_le_left)
  · apply decode
    exact comp (y := y) (Ascent.flip (inf_le_left.trans inf_le_right))
      (inf_le_right.trans inf_le_right)

end FixedCardinal.SectionHost.ZeroQuot
