import IU1636Stalk

/-! Local algebra of arbitrary moving names in the multiplicative
closure of a small family of sections. -/
noncomputable section
namespace IU.Model1636.Hosts.Semi
open Steps Cardinal IU1632 IU1645 IU.Root.Ch17.JointGroups.Boundary
variable {A X : Type} [CompleteBooleanAlgebra A] [SemigroupWithZero X]

structure Bank (A X : Type) [CompleteBooleanAlgebra A] [SemigroupWithZero X]
    extends Palette A (Ultra A) X lam where
  zero : toPalette.covered 0
  mul : ∀ i j, ∃ k, toPalette.rep i * toPalette.rep j = toPalette.rep k

namespace Bank
variable (C : Bank A X) {q p : A} {x y : Ultra A → X}

theorem prod {z t : Ultra A → X} (h : q ≤ C.v.eqv x y) (g : q ≤ C.v.eqv z t) :
    q ≤ C.v.eqv (x*z) (y*t) :=
  (le_inf h g).trans ((C.v.meet _ _).trans (C.v.mono fun _ hh => congrArg₂ (· * ·) hh.1 hh.2))

theorem closed (hx : C.covered x) (hy : C.covered y) : C.covered (x*y) := by
  change (⊤ : A) ≤ ⨆ i, C.v.eqv (x*y) (C.rep i)
  apply (le_inf hx hy).trans
  rw [iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  obtain ⟨k,hk⟩ := C.mul i j
  refine le_iSup_of_le k ?_
  rw [← hk]
  exact C.prod inf_le_left inf_le_right

def object : Semi A where
  carrier x := x.agree (C.encode (C.decode x))
  mul x y := C.encode (C.decode x * C.decode y)

theorem mem (hx : C.covered x) : C.object.has q (C.encode x) :=
  C.enc hx (C.hasDecode _) (C.v.rev (C.decoded hx))

theorem equal (hx : C.covered x) (hy : C.covered y) :
    q ≤ (C.encode x).agree (C.encode y) ↔ q ≤ C.v.eqv x y := by
  refine ⟨fun h => C.v.trans (C.v.rev (C.decoded hx)) ?_,C.enc hx hy⟩
  exact C.v.trans (h.trans (C.decode_congr _ _)) (C.decoded hy)

theorem mul_correct (hx : C.covered x) (hy : C.covered y) :
    q ≤ (C.object.mul (C.encode x) (C.encode y)).agree (C.encode (x*y)) :=
  C.enc (C.closed (C.hasDecode _) (C.hasDecode _)) (C.closed hx hy)
    (C.prod (C.decoded hx) (C.decoded hy))

theorem laws (p : A) : C.object.Laws p := by
  constructor
  · intro q _ x y hx he
    exact Test.trans (rev he) (Test.trans hx (C.enc (C.hasDecode _) (C.hasDecode _)
      (he.trans (C.decode_congr x y))))
  · exact fun _ _ _ _ _ _ => C.mem (C.closed (C.hasDecode _) (C.hasDecode _))
  · intro q _ x y z t _ _ h g
    exact C.enc (C.closed (C.hasDecode _) (C.hasDecode _)) (C.closed (C.hasDecode _)
      (C.hasDecode _)) (C.prod (h.trans (C.decode_congr _ _)) (g.trans (C.decode_congr _ _)))
  · intro q _ x y z _ _ _
    refine C.enc (C.closed (C.hasDecode _) (C.hasDecode _)) (C.closed (C.hasDecode _)
      (C.hasDecode _)) (C.v.trans (C.prod (C.decoded (C.closed (C.hasDecode x) (C.hasDecode y)))
        (C.v.refl (C.decode z))) ?_)
    rw [mul_assoc]
    exact C.prod (C.v.refl _) (C.v.rev (C.decoded (C.closed (C.hasDecode y) (C.hasDecode z))))

theorem term (v : ℕ → Point A) (w : Word) :
      C.covered (w.eval (C.decode ∘ v)) ∧
      q ≤ C.v.eqv (C.decode (C.object.eval (C.encode 0) v w)) (w.eval (C.decode ∘ v)) := by
  induction w with
  | zero => exact ⟨C.zero,C.decoded C.zero⟩
  | var i => exact ⟨C.hasDecode _,C.v.refl _⟩
  | mul a b ha hb =>
    exact ⟨C.closed ha.1 hb.1,C.v.trans (C.decoded (C.closed (C.hasDecode _) (C.hasDecode _)))
      (C.prod ha.2 hb.2)⟩

theorem typed_term {v : ℕ → Point A} (h : ∀ i, C.object.has q (v i)) (w : Word) :
    C.object.has q (C.object.eval (C.encode 0) v w) := by
  cases w with
  | zero => exact C.mem C.zero
  | var i => exact h i
  | mul => exact C.mem (C.closed (C.hasDecode _) (C.hasDecode _))

theorem models {E : Theory A} (read : ∀ b, C.v.run {U | U.holds b} = b)
    (he : ∀ U, ∀ w ∈ active p E U, ∀ v : ℕ → Point A,
      w.1.eval (fun i => C.decode (v i) U) = w.2.eval (fun i => C.decode (v i) U)) :
    C.object.Models p E (C.encode 0) := by
  refine ⟨C.laws p,C.mem C.zero,?_,?_,?_⟩
  · intro q _ x _
    refine C.enc (C.closed (C.hasDecode _) (C.hasDecode _)) C.zero
      (C.v.trans (C.prod (C.decoded C.zero) (C.v.refl (C.decode x))) ?_)
    rw [zero_mul]
    exact C.v.refl _
  · intro q _ x _
    refine C.enc (C.closed (C.hasDecode _) (C.hasDecode _)) C.zero
      (C.v.trans (C.prod (C.v.refl (C.decode x)) (C.decoded C.zero)) ?_)
    rw [mul_zero]
    exact C.v.refl _
  · intro q hq w hw v hv
    refine Test.trans (C.typed_term hv w.1) (Test.trans (C.enc (C.hasDecode _) (C.hasDecode _)
      (C.v.trans (C.term (q := q) v w.1).2 (C.v.trans ?_ (C.v.rev (C.term (q := q) v w.2).2))))
      (rev (C.typed_term hv w.2)))
    refine ((le_inf hq hw).trans_eq (read _).symm).trans (C.v.mono fun U hU => ?_)
    have atU (w : Word) : w.eval (C.decode ∘ v) U = w.eval (fun i => C.decode (v i) U) :=
      Word.map_eval (fun x : Ultra A → X => x U) rfl (fun _ _ => rfl) _ w
    exact (atU _).trans ((he U w hU v).trans (atU _).symm)

end Bank
end IU.Model1636.Hosts.Semi
