import ReadWords1796

/-! Exact comparison of the integral neighbourhood tests and the
norms on the rational quotient, at the original generic filter. -/
noncomputable section
namespace IU1796.WordHost
open Cardinal Filter IU1794.Extension FixedCardinal FixedCardinal.SectionHost IU1796.Selector
open ZeroQuot
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {V : Field.{u}} {p : ℝ}

structure ClosedWords (M : Hull.{u}) : Prop where
  one : Has M (1 : Free.{u})
  mul : ∀ i j : Free.{u}, Has M i → Has M j → Has M (i*j)
  inv : ∀ i : Free.{u}, Has M i → Has M i⁻¹
  lift : ∀ i : Free.{u}, Has M i → Has M (words i)
  seq : ∀ n, Has M (ZeroQuot.seq.{u} n)

theorem closed_words : ∀ᶠ M in club, ClosedWords.{u} M := by
  filter_upwards [has (1 : Free.{u}),diagonalS fun i : Free.{u} => diagonalS fun j => has (i*j),
    diagonalS fun i : Free.{u} => (has i⁻¹).and (has (words i)),
    countably fun n => has (ZeroQuot.seq.{u} n)] with M id m i r
  exact ⟨id,fun a b ha hb => m _ ha _ hb,fun a ha => (i _ ha).1,fun a ha => (i _ ha).2,r⟩

def liftWord {h : Closed M} (k : ClosedWords M) (w : Free.{u}) (hw : Has M w) :
    Selector.carrier h := ⟨words w,k.lift w hw⟩

variable {h : Closed M} {k : ClosedWords M} {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℚ E] {π : Selector.carrier h →ₗ[ℚ] E}

def ExactBalls (G : Generic M C.{u}) (V : Field.{u}) (k : ClosedWords M)
    (π : Selector.carrier h →ₗ[ℚ] E) : Prop :=
  ∀ w : Free.{u}, ∀ hw : Has M w, ∀ i, G.holds (SectionHost.near V i w) ↔
    ‖π (liftWord k w hw)‖ < (eps (levels i)).val

theorem read_balls (f : Frame V p) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M, ∀ k : ClosedWords M,
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℚ E]
        (π : Selector.carrier h →ₗ[ℚ] E), Form h G (cuts f) π → ExactBalls G V k π := by
  filter_upwards [snapshot f] with M r G h k E _ _ π form w hw i
  obtain ⟨g,_,read⟩ := r G h
  let x : Selector.carrier h := liftWord k w hw
  have v := read x
  have b (q : ℚ) := ((cut_read v q).symm.trans (form.2 x q))
  have eq : g x = ‖π x‖ := le_antisymm
    (le_of_forall_rat_lt_imp_le fun q t => ((b q).mp t).le)
    (le_of_forall_rat_lt_imp_le fun q t => ((b q).mpr t).le)
  exact (holds_length v w rfl i).trans (by rw [eq])

theorem lift_mul (w v : Free.{u}) (hw : Has M w) (hv : Has M v) :
    liftWord (h := h) k (w*v) (k.mul w v hw hv) = liftWord k w hw + liftWord k v hv :=
  Subtype.ext (words_mul _ _)

theorem lift_inv (w : Free.{u}) (hw : Has M w) :
    liftWord (h := h) k w⁻¹ (k.inv w hw) = -liftWord k w hw :=
  Subtype.ext (words_inv _)

theorem same_norm (balls : ExactBalls G V k π) {w v : Free.{u}} (hw : Has M w) (hv : Has M v)
    (eq : Same G (cls V w) (cls V v)) :
    π (liftWord k w hw) = π (liftWord k v hv) := by
  have empty : ‖π (liftWord k (w⁻¹ * v) (k.mul _ _ (k.inv _ hw) hv))‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra! t
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt t
    have r := (balls (w⁻¹ * v) (k.mul _ _ (k.inv _ hw) hv) (ZeroQuot.seq n)).mp
      (G.mono ((ZeroQuot.decode le_rfl).trans (iInf_le _ _)) eq)
    rw [ZeroQuot.seq,(levels_onto n).choose_spec] at r
    exact (not_lt_of_ge r.le) hn
  rw [norm_eq_zero,lift_mul _ _ (k.inv _ hw) hv,lift_inv _ hw,map_add,map_neg] at empty
  exact (neg_add_eq_zero.mp empty)

end IU1796.WordHost
