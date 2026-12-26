import IU841Codes

/-! First-order definability of test codes and their actual integral
scores. This is needed to apply countable choice *inside* the structure. -/
open FirstOrder
namespace IU841.Form
universe u
variable {M : Type u} [Language.graph.Structure M]
  {α : Type} {x y z : (α → M) → M}

def Formula1 (A : M → Prop) :=
  ∀ {β : Type} {u : (β → M) → M}, V u → P (fun v => A (u v))

theorem elDef (a : M) : Formula1 (el a) := fun hv => mem hv (param _)

theorem relDef {A B : M → Prop} (ha : Formula1 A) (hb : Formula1 B) :
    Formula1 (rel A B) := by
  intro β u hu
  unfold rel
  apply all
  apply imp (mem (varAt _) (liftV hu))
  apply ex
  apply ex
  exact both (ha (varAt _)) (both (hb (varAt _))
    (opDef (varAt _) (varAt _) (varAt _)))

theorem fnDef {B : M → Prop} (hb : Formula1 B) (hx : V x) (hy : V y) :
    P (fun v => fn (el (x v)) B (y v)) := by
  unfold fn rel ExistsUnique
  apply both
  · apply all
    apply imp (mem (varAt _) (liftV hy))
    apply ex
    apply ex
    exact both (mem (varAt _) (liftV (liftV (liftV hx)))) (both (hb (varAt _))
      (opDef (varAt _) (varAt _) (varAt _)))
  · apply all
    apply imp (mem (varAt _) (liftV hx))
    apply ex
    apply both (both (hb (varAt _)) (apDef (liftV (liftV hy)) (varAt _) (varAt _)))
    apply all
    exact imp (both (hb (varAt _)) (apDef (liftV (liftV (liftV hy))) (varAt _) (varAt _)))
      (equal (varAt _) (varAt _))

theorem scDef (hx : V x) (hy : V y) : P (fun v => sc (x v) (y v)) := by
  unfold sc spec
  apply all
  exact equiv (mem (varAt _) (liftV hy)) (either (mem (varAt _) (liftV hx))
    (equal (varAt _) (liftV hx)))

theorem naDef (d : Data M) (hx : V x) (hy : V y) (hz : V z) :
    P (fun v => d.na (x v) (y v) (z v)) := by
  unfold Data.na
  apply both (mem hx (param _))
  apply both (mem hy (param _))
  apply both (mem hz (param _))
  apply ex
  apply ex
  apply both (scDef (liftV (liftV hy)) (varAt _))
  apply both (fnDef (elDef _) (varAt _) (varAt _))
  apply both (apDef (varAt _) (param _) (liftV (liftV hx)))
  apply both (apDef (varAt _) (liftV (liftV hy)) (liftV (liftV hz)))
  apply all
  apply all
  apply all
  apply all
  exact imp (mem (varAt _) (liftV (liftV (liftV (liftV (liftV (liftV hy)))))))
    (imp (scDef (varAt _) (varAt _))
      (imp (apDef (varAt _) (varAt _) (varAt _))
        (imp (apDef (varAt _) (varAt _) (varAt _)) (scDef (varAt _) (varAt _)))))

theorem dblDef (d : Data M) (hx : V x) (hy : V y) :
    P (fun v => d.dbl (x v) (y v)) := by
  unfold Data.dbl Data.step
  apply ex
  apply ex
  apply ex
  exact both (scDef (liftV (liftV (liftV hy))) (varAt _))
    (both (apDef (liftV (liftV (liftV hx))) (liftV (liftV (liftV hy))) (varAt _))
      (both (apDef (liftV (liftV (liftV hx))) (varAt _) (varAt _))
        (naDef d (varAt _) (varAt _) (varAt _))))

theorem numDef (d : Data M) : Formula1 d.num := by
  intro β u hu
  unfold Data.num
  apply both (fnDef (elDef _) (param _) hu)
  apply both
  · apply all
    apply imp (mem (varAt _) (param _))
    apply either (dblDef d (liftV hu) (varAt _))
    unfold Data.step
    apply ex
    apply ex
    apply ex
    apply both (scDef (varAt _) (varAt _))
    apply both (apDef (liftV (liftV (liftV (liftV hu)))) (varAt _) (varAt _))
    apply both (apDef (liftV (liftV (liftV (liftV hu)))) (varAt _) (varAt _))
    apply ex
    exact both (naDef d (varAt _) (varAt _) (varAt _)) (scDef (varAt _) (varAt _))
  · apply all
    apply imp (mem (varAt _) (param _))
    apply ex
    exact both (mem (varAt _) (param _)) (both (subDef (varAt _) (varAt _))
      (dblDef d (liftV (liftV hu)) (varAt _)))

theorem leDef (hx : V x) (hy : V y) : P (fun v => le (x v) (y v)) := by
  unfold le
  apply all
  apply all
  apply all
  exact imp (apDef (liftV (liftV (liftV hx))) (varAt _) (varAt _))
    (imp (apDef (liftV (liftV (liftV hy))) (varAt _) (varAt _))
      (subDef (varAt _) (varAt _)))

theorem plusDef (d : Data M) (hx : V x) (hy : V y) (hz : V z) :
    P (fun v => d.plus (x v) (y v) (z v)) := by
  unfold Data.plus
  apply both (numDef d hx)
  apply both (numDef d hy)
  apply both (numDef d hz)
  apply all
  apply all
  apply all
  apply all
  apply imp (apDef (liftV (liftV (liftV (liftV hx)))) (varAt _) (varAt _))
  apply imp (apDef (liftV (liftV (liftV (liftV hy)))) (varAt _) (varAt _))
  apply imp (apDef (liftV (liftV (liftV (liftV hz)))) (varAt _) (varAt _))
  apply ex
  exact both (naDef d (varAt _) (varAt _) (varAt _))
    (either (equal (varAt _) (varAt _)) (scDef (varAt _) (varAt _)))

theorem wordDef (d : Data M) : Formula1 d.word := by
  intro β u hu
  unfold Data.word
  apply ex
  exact both (mem (varAt _) (param _)) (fnDef (elDef _) (varAt _) (liftV hu))

theorem testDef (d : Data M) (L : M) : Formula1 (d.test L) := by
  intro β u hu
  unfold Data.test
  apply both (fnDef (relDef (wordDef d) (wordDef d)) (param _) hu)
  apply all
  apply all
  apply all
  apply imp (apDef (liftV (liftV (liftV hu))) (varAt _) (varAt _))
  apply imp (neg (equal (varAt _) (param _)))
  apply imp (mem (varAt _) (param _))
  apply ex
  apply ex
  apply both
  · unfold read spec
    apply ex
    apply both
    · apply all
      exact equiv (mem (varAt _) (varAt _))
        (both (mem (varAt _) (param _)) (rectDef (varAt _) (varAt _) (varAt _)))
    · exact apDef (param _) (varAt _) (varAt _)
  · refine both ?_ (leDef (varAt _) (varAt _))
    unfold Data.eps
    apply both (numDef d (varAt _))
    apply both (apDef (varAt _) (varAt _) (param _))
    apply all
    exact imp (mem (varAt _) (param _)) (imp (subDef (varAt _) (varAt _))
      (dblDef d (varAt _) (varAt _)))

set_option maxHeartbeats 800000 in
theorem lowerDef (d : Data M) (L : M) (hx : V x) (hy : V y) (hz : V z) :
    P (fun v => d.lower d.C L (x v) (y v) (z v)) := by
  unfold Data.lower
  apply both (numDef d hz)
  apply ex
  apply ex
  apply ex
  apply ex
  have h₁ := liftV (liftV (liftV (liftV hx)))
  have h₂ := liftV (liftV (liftV (liftV hy)))
  have h₃ := liftV (liftV (liftV (liftV hz)))
  apply both (apDef (param _) h₂ (varAt _))
  apply both (scDef (varAt _) (varAt _))
  apply both (fnDef (numDef d) (varAt _) (varAt _))
  apply both (apDef (varAt _) (param _) (param _))
  apply both (apDef (varAt _) (varAt _) (varAt _))
  apply both
  · apply all
    apply imp (mem (varAt _) (varAt _))
    apply ex
    apply ex
    apply ex
    apply ex
    apply both (scDef (varAt _) (varAt _))
    apply both (apDef (varAt _) (varAt _) (varAt _))
    apply both (apDef (varAt _) (varAt _) (varAt _))
    refine both ?_ (plusDef d (varAt _) (varAt _) (varAt _))
    unfold read spec
    apply ex
    refine both ?_ (apDef (param _) (varAt _) (varAt _))
    apply all
    apply equiv (mem (varAt _) (varAt _))
    apply both (mem (varAt _) (param _))
    apply ex
    apply ex
    exact both
      (apDef (liftV (liftV (liftV (liftV (liftV (liftV (liftV (liftV (liftV h₁)))))))))
        (varAt _) (varAt _))
      (both (apDef (varAt _)
        (liftV (liftV (liftV (liftV (liftV (liftV (liftV (liftV (liftV h₂)))))))))
        (varAt _)) (mem (varAt _) (varAt _)))
  · apply all
    apply all
    apply all
    exact imp (naDef d (liftV (liftV (liftV h₂))) (varAt _) (varAt _))
      (imp (apDef (varAt _) (varAt _) (varAt _))
        (apDef (liftV (liftV (liftV h₃))) (varAt _) (varAt _)))

theorem lowerImageDef (d : Data M) (L : M) (hx : V x) (hy : V y) :
    P (fun v => ∃ n, d.N n ∧ d.lower d.C L (x v) n (y v)) := by
  apply ex
  exact both (mem (varAt _) (param _)) (lowerDef d L (liftV hx) (varAt _) (liftV hy))

theorem hitVar (d : Data M) (hx : V x) (hy : V y) (hz : V z) :
    P (fun v => d.hit (x v) (y v) (z v)) := by
  unfold Data.hit
  apply ex
  apply both (apDef (param _) (varAt _) (liftV hz))
  apply all
  apply all
  exact imp (apDef (liftV (liftV (liftV hx))) (varAt _) (varAt _))
    (imp (neg (equal (varAt _) (param _)))
      (rectDef (varAt _) (liftV (liftV (liftV hy))) (varAt _)))

theorem scoreDef (d : Data M) (L K : M) (hx : V x) (hy : V y) :
    P (fun v => d.score L K (x v) (y v)) := by
  unfold Data.score Data.integral
  apply ex
  apply both (fnDef (numDef d) (param _) (varAt _))
  apply both
  · apply all
    apply all
    apply imp (mem (varAt _) (param _))
    apply equiv (apDef (varAt _) (varAt _) (varAt _))
    unfold read spec
    apply ex
    refine both ?_ (apDef (param _) (varAt _) (varAt _))
    apply all
    exact equiv (mem (varAt _) (varAt _))
      (hitVar d (liftV (liftV (liftV (liftV (liftV hx))))) (varAt _) (varAt _))
  · unfold Data.supV
    apply both (numDef d (liftV hy))
    apply both
    · apply all
      exact imp (lowerImageDef d L (varAt _) (varAt _)) (leDef (varAt _) (liftV (liftV hy)))
    · apply all
      apply imp (numDef d (varAt _))
      refine imp ?_ (leDef (liftV (liftV hy)) (varAt _))
      apply all
      exact imp (lowerImageDef d L (varAt _) (varAt _)) (leDef (varAt _) (varAt _))

end IU841.Form
