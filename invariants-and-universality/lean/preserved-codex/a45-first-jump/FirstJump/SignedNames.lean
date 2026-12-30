import FirstJump.Transfer.Compatibility

/-! Signed rational names for the internal test. Truncation at zero
preserves all nonnegative lower cuts. The dyadic conversion is supplied
by the Transfer compatibility package. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Cubical (rank)
open RR.Internal.Rounding (times times_pow)
open FirstJump.Transfer.Internal (leftCE_iff_rational)
noncomputable section
namespace FirstJump.SignedNames
universe u
variable {M : Model.{u}} {y m : Real M} {i k t x d : N M}
open Classical Computes
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

open RR.Internal.Rounding (times_mono times_comm times_zero times_add)
open FirstJump.Transfer.Internal (cut_eq)

/-- The numerator at stage s is the signed difference a(s) − d(s).
Only nonnegative dyadic cuts are needed since the scalar is nonnegative. -/
def SignedName (m : Real M) (a d b : Fn M) :=
  (∀ s, 0 < b s) ∧
  (∀ s t, s ≤ t →
    plus (times (b t) (a s)) (times (b s) (d t)) ≤
    plus (times (b s) (a t)) (times (b t) (d s))) ∧
  ∀ i k, (∃ s, plus (times (b s) k) (stretch (d s) i) < stretch (a s) i) ↔
    (∃ t, stretch k t < stretch (rank m t) i)

def SignedLeftCE (y m : Real M) :=
  ∃ a d b, Computes (bit y) a ∧ Computes (bit y) d ∧ Computes (bit y) b ∧
    SignedName m a d b

private theorem truncate_mono {a c e b q : N M}
    (h : plus (times q a) (times b e) ≤ plus (times b c) (times q d)) :
    times q (cut a d) ≤ times b (cut c e) := by
  rcases total a d with l|l
  · rw [(cut_le _ _).mpr l,times_zero]
    exact zle _
  have g : c ≤ plus e (cut c e) := by
    rcases total c e with r|r
    · exact ll r (leP _ _)
    rw [cut_eq (le_of_lt r)]
    exact refl _
  have v := times_mono g b
  rw [times_comm c,times_comm (plus _ _),times_add] at v
  have p := cut_eq (le_of_lt l)
  have f : times q a = plus (times q d) (times q (cut a d)) := by
    rw [← times_add,p]
  rw [f] at h
  have z := ll h (monoL (times q d) v)
  rw [add_assoc,comm (times q (cut a d)),comm _ (times q d)] at z
  exact (total _ _).resolve_right fun u => nlt z (strictR _ (strictR _ u))

private theorem truncate_cut {a : N M} :
    k < stretch (cut a d) i ↔ plus k (stretch d i) < stretch a i := by
  rcases total a d with h|h
  · rw [(cut_le _ _).mpr h,zero_stretch]
    exact ⟨fun g => (nlt (zle _) g).elim,
      fun g => (nlt (ll (stretch_mono _ h) (leQ _ _)) g).elim⟩
  have q : stretch a i = plus (stretch d i) (stretch (cut a d) i) := by
    rw [← stretch_add,cut_eq (le_of_lt h)]
  rw [q,comm k]
  exact ⟨strictR _,fun g => (total _ _).resolve_left fun u => nlt (monoR _ u) g⟩

theorem signed_rational : SignedLeftCE y m ↔ Minima.Internal.RationalLeftCE y m := by
  constructor
  · rintro ⟨a,d,b,u,v,w,p,g,h⟩
    refine ⟨fun s => cut (a s) (d s),b,u.cut v,w,p,fun s t l => truncate_mono (g s t l),?_⟩
    intro i k
    simp only [truncate_cut]
    exact h i k
  rintro ⟨a,b,u,v,p,g,h⟩
  refine ⟨a,fun _ => 0,b,u,kon 0,v,p,?_,?_⟩
  · simpa only [times_zero,p0] using g
  simpa only [zero_stretch,p0] using h

theorem signed_iff :
    Internal.LeftCE y m ↔ SignedLeftCE y m :=
  leftCE_iff_rational.trans signed_rational.symm

end FirstJump.SignedNames
