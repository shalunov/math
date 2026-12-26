import IU1636Guest

/-! The four repairs for the internal zero-semigroup row. Add the
triple identity only after proving it in every local named model.
Stalks are used for finite equational consequences alone. -/
noncomputable section
namespace IU.Model1636.Hosts.Semi
open Steps Cardinal IU1632 IU1645 IU.Root.Ch17.JointGroups.Boundary SemigroupTests
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A} {E : Theory A}
variable {G : Semi A} {o x y : Point A} {U : Ultra A}

def Triple (E : Theory A) : Prop :=
  ∀ p, ∀ G : Semi A, ∀ o, G.Models p E o → ∀ a b c, G.has p a → G.has p b → G.has p c →
    p ≤ (G.mul (G.mul a b) c).agree o

def shortTheory (E : Theory A) (U : Ultra A) : Set (Word × Word) :=
  insert (.mul (.mul (.var 0) (.var 1)) (.var 2),.zero) {w | U.holds (E w)}

theorem short_nil (E : Theory A) (U : Ultra A) :
    TripleLaw.{0} (shortTheory E U) := by
  intro S _ h a b c
  let v (n : ℕ) := if n = 0 then a else if n = 1 then b else c
  exact h _ (Set.mem_insert _ _) v

theorem Models.restrict (h : G.Models p E o) (hq : q ≤ p) : G.Models q E o := by
  exact ⟨⟨fun _ h' => h.ext _ (h'.trans hq),fun _ h' => h.mul_mem _ (h'.trans hq),
    fun _ h' => h.mul_congr _ (h'.trans hq),fun _ h' => h.assoc _ (h'.trans hq)⟩,
    hq.trans h.zero,fun _ h' => h.left _ (h'.trans hq),fun _ h' => h.right _ (h'.trans hq),
    fun _ h' => h.eqns _ (h'.trans hq)⟩

structure Repairs (G : Semi A) (o x y : Point A) (F : Set (Word × Word)) (U : Ultra A) : Prop where
  trivial : TrivialLaw.{0} F → U.holds (x.agree o)
  null : NullLaw.{0} F → U.holds ((G.mul x y).agree o)
  square : SquareLaw.{0} F → U.holds (x.agree y) → U.holds ((G.mul x y).agree o)
  comm : CommLaw.{0} F → U.holds ((G.mul x y).agree (G.mul y x))

theorem repairs (ht : Triple E) (hg : G.Models q E o) (hx : G.has q x) (hy : G.has q y)
    (hu : U.holds q) : Repairs G o x y (shortTheory E U) U := by
  obtain ⟨S,inst,π,hs,hz,hm,he,hM⟩ := quotient_model hg U hu
  let M := {a // G.has q a}
  let a : M := ⟨x,hx⟩
  let b : M := ⟨y,hy⟩
  let z : M := ⟨o,hg.zero⟩
  let m (u v : M) : M := ⟨G.mul u.val v.val,hg.mul_mem q le_rfl _ _ u.property v.property⟩
  have model : IU.Root.Ch17.JointGroups.Boundary.Models (shortTheory E U) S := by
    intro w hw v
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · change v 0 * v 1 * v 2 = 0
      obtain ⟨i,hi⟩ := hs (v 0)
      obtain ⟨j,hj⟩ := hs (v 1)
      obtain ⟨k,hk⟩ := hs (v 2)
      rw [← hi,← hj,← hk,← hm,← hm,← hz,he]
      exact U.up (ht q G o hg _ _ _ i.property j.property k.property) hu
    · exact hM w (U.meet hu hw) v
  refine ⟨fun h => (he a z).mp ((h S model _).trans hz.symm),
    fun h => (he (m a b) z).mp ((hm a b).trans ((h S model _ _).trans hz.symm)),?_,?_⟩
  · intro h hxy
    have e := (he a b).mpr hxy
    exact (he (m a b) z).mp ((hm a b).trans (by rw [e,h S model,hz]))
  · intro h
    exact (he (m a b) (m b a)).mp ((hm a b).trans ((h S model _ _).trans (hm b a).symm))

def square (G : Semi A) (p : A) (x : Point A) : A :=
  ⨆ a, ⨆ b, p ⊓ G.carrier a ⊓ G.carrier b ⊓ (G.mul a b).agree x

theorem in_square (h : q ≤ p) (hx : G.has q x) (hy : G.has q y) :
    q ≤ G.square p (G.mul x y) :=
  le_iSup_of_le x (le_iSup_of_le y (le_inf (le_inf (le_inf h hx) hy) (refl _ _)))

theorem square_ann (ht : Triple E) (hg : G.Models p E o) (hy : G.has q y) :
    q ⊓ G.square p x ≤ (G.mul x y).agree o ⊓ (G.mul y x).agree o := by
  unfold square
  simp only [inf_iSup_eq]
  refine iSup_le fun a => iSup_le fun b => ?_
  let r := q ⊓ (p ⊓ G.carrier a ⊓ G.carrier b ⊓ (G.mul a b).agree x)
  have hp : r ≤ p := inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have h := hg.restrict hp
  have ha : G.has r a := inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hb : G.has r b := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have he : r ≤ (G.mul a b).agree x := inf_le_right.trans inf_le_right
  have hy' : G.has r y := inf_le_left.trans hy
  have hm := h.mul_mem _ le_rfl _ _ ha hb
  exact le_inf (Test.trans (rev (h.mul_congr _ le_rfl _ _ _ _ hm hy' he (refl _ _)))
    (ht r G o h _ _ _ ha hb hy')) (Test.trans
    (rev (h.mul_congr _ le_rfl _ _ _ _ hy' hm (refl _ _) he)) (Test.trans
      (rev (h.assoc _ le_rfl _ _ _ hy' ha hb)) (ht r G o h _ _ _ hy' ha hb)))

end IU.Model1636.Hosts.Semi
