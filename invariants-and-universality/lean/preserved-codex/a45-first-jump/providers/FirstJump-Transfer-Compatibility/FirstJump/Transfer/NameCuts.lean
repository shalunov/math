import FirstJump.InternalSpec
import FirstJump.Transfer.Internal

/-! Compare the integration branch's variable-denominator dyadic
presentation with the private Minima rational lower-cut presentation. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal.Cubical RR.Internal.Rounding
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
variable {x y m : Real M} {a b : Fn M} {i j n p k r t s : N M}

theorem scaleSucc (v n : N M) :
    stretch (S v) n = plus (stretch v n) (pow n) := by
  rw [show S v = plus v 1 by rw [show (1:N M) = S 0 from rfl,ps,p0],stretch_add]
  rfl

/-- A strict integer comparison has a gap of at least one tick.
Refining by i+1 adds enough precision to lose 2^i ticks. -/
theorem strictGap (h : stretch k n < stretch r i) :
    plus (stretch k (plus n (S i))) (pow i) < stretch (stretch r (S i)) i := by
  have d := stretch_mono (S i) (Sle.mpr h)
  rw [scaleSucc,← stretch_assoc,stretch_swap r] at d
  apply tll _ d
  apply strictR
  have z := strictR (pow i) (pow_pos i)
  rw [p0] at z
  rw [pow,pow,stretch_s]
  exact z

theorem upperCut (h : stretch k p < stretch r i)
    (b : ∀ n, stretch r n ≤ stretch (S (rank m n)) p) :
    ∃ n, stretch k n < stretch (rank m n) i := by
  let j := plus p (S i)
  have l := b j
  have g : stretch r (S i) ≤ S (rank m j) := by
    apply cancel_stretch (n:=p)
    rw [← stretch_assoc,comm (S i)]
    exact l
  have c := tll (strictGap h) (stretch_mono i g)
  rw [scaleSucc] at c
  exact ⟨j,(total _ _).resolve_left fun a => nlt (monoL _ a) c⟩

theorem lowerCut (h : stretch k n < stretch (rank m n) i)
    (b : ∀ j, ∃ s, stretch (rank m j) (lo (a s)) ≤
      plus (stretch (hi (a s)) j) (pow (lo (a s)))) :
    ∃ s, stretch k (lo (a s)) < stretch (hi (a s)) i := by
  let j := plus n (S i)
  obtain ⟨s,g⟩ := b j
  have l := tll (strictGap h) (stretch_mono i (rankLower m n (S i)))
  have p := stretch_lt (lo (a s)) l
  have q := stretch_mono i g
  rw [stretch_add,stretch_swap (hi (a s)),scaled_pow] at q
  rw [stretch_add,stretch_swap k,stretch_swap (rank m _)] at p
  have u := tll p q
  exact ⟨s,(total _ _).resolve_left fun t => nlt (monoL _ (stretch_mono j t)) u⟩

theorem dyadic_to_rational (h : FirstJump.Internal.LeftCE x m) :
    Minima.Internal.RationalLeftCE x m := by
  obtain ⟨a,c,v,l,b⟩ := h
  refine ⟨fun s => hi (a s),fun s => pow (lo (a s)),c.right,shiftPC (kon 1) c.left,
    fun _ => pow_pos _,?_,?_⟩
  · intro s t u
    rw [times_pow,times_pow]
    exact v s t u
  intro i k
  simp only [times_pow]
  exact ⟨fun ⟨s,t⟩ => upperCut t (l s),fun ⟨_,t⟩ => lowerCut t b⟩

end FirstJump.Transfer.Internal
