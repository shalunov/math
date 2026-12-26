import J821GameSentence
open IU16410 IU823FO
noncomputable section
namespace IU821FO.Uniform
universe u
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {p q : ∀ M : Model.{u}, E M → Prop}
variable {f g : ∀ M : Model.{u}, E M → M.obj}
variable {i j : ∀ M : Model.{u}, E M → N M}
variable {x y : ∀ M : Model.{u}, E M → Real M}

variable {k l : ∀ M : Model.{u}, E M → N M}
theorem U.cyl (a : R x) (t : B i) :
    U fun M s => InCyl (x M s) (i M s) := by
  apply U.allN
  let w := B.norm (T.at.{u} 0)
  exact (w.lt t.up.lo).imp ((B.bit a.up w).eq (t.up.look w).bool)
theorem U.mark (a : R x) (b : B i) (t : B j) :
    U fun M s => Mark (x M s) (i M s) (j M s) := (b.cp t).v.mem a.v
theorem U.openAt (a : R x) (b : B i) (t : R y) :
    U fun M s => OpenAt (x M s) (i M s) (y M s) := by
  apply U.exN
  let w := B.norm (T.at.{u} 0)
  exact (U.mark a.up b.up w).and (U.cyl t.up w)
theorem U.allOpen (a : R x) (t : R y) :
    U fun M s => AllOpen (x M s) (y M s) := by
  apply U.allN
  exact U.openAt a.up (B.norm (T.at 0)) t.up
theorem U.dense (a : R x) : U fun M s => Dense (x M s) := by
  apply U.allN; apply U.allN; apply U.exR
  let b := R.view (T.at.{u} 0)
  exact (U.cyl b (B.norm (T.at 1))).and (U.openAt a.up.up.up (B.norm (T.at 2)) b)
theorem U.level (a : B i) (t : B j) :
    U fun M s => Level (i M s) (j M s) := by
  apply U.exR
  exact t.up.eq (B.cyl (R.view (T.at 0)) a.up)
theorem U.hit (a : R x) (b : B i) (c : B j) (t : B k) :
    U fun M s => Hit (x M s) (i M s) (j M s) (k M s) := by
  apply U.exR
  let z := R.view (T.at.{u} 0)
  apply U.and (t.up.eq (B.cyl z c.up))
  apply U.exN
  let w := B.norm (T.at.{u} 0)
  exact (w.lo.le c.up.up).and ((U.mark a.up.up b.up.up w).and (U.cyl z.up w))
theorem U.slot (a : R x) (b : B i) (c : B j) (t : B k) :
    U fun M s => Slot (x M s) (i M s) (j M s) (k M s) := by
  apply U.exN; apply U.exN
  let m := B.norm (T.at.{u} 1)
  let n := B.norm (T.at.{u} 0)
  exact (t.up.up.eq (m.cp n)).and
    ((U.hit a.up.up b.up.up c.up.up m).and (U.level b.up.up n))
theorem U.small (a : R x) : U fun M s => Small (x M s) := by
  apply U.allN; apply U.allN; apply U.ex
  let b := B.norm (T.at.{u} 3)
  let c := B.norm (T.at.{u} 2)
  let m := B.norm (T.at.{u} 0)
  let v := U.slot a.up.up.up.up b c m
  let t := B.val (T.at 1) m
  apply U.and
  · apply U.allN
    exact v.imp (U.level c t)
  · apply U.allN; apply U.allN
    exact v.up.imp ((U.slot a.up.up.up.up.up b.up c.up m).imp
      ((t.up.eq (B.val (T.at 2) m)).imp (m.up.eq m)))
theorem U.rel (a : T f) (b : R x) (c : R y) : U fun M s => Rel (f M s) (x M s) (y M s) :=
  (b.v.ord c.v).mem a
theorem U.reads {z : ∀ M : Model.{u}, E M → Real M} (a : R x) (b : R y) (c : R z) :
    U fun M s => Reads (x M s) (y M s) (z M s) := by
  apply U.allN
  let m := B.norm (T.at.{u} 0)
  apply U.iff ((B.bit c.up m).eq B.one)
  apply U.exN; apply U.allN
  exact U.openAt a.up.up.up (m.up.up.cp (m.up.cp m)) b.up.up.up

theorem U.borel (a : T f) (t : R x) : U fun M s => Borel (f M s) (x M s) := by
  let b := R.view (T.at.{u} 0)
  apply U.and
  · apply U.all; apply U.iff ((T.at 0).mem a.up)
    apply U.exR; apply U.exR
    exact ((T.at 2).eq (b.up.v.ord b.v)).and (U.reads t.up.up.up b.up b)
  apply U.and
  · apply U.allR; apply U.exR
    exact U.rel a.up.up b.up b
  · apply U.allR; apply U.allR; apply U.allR
    exact (U.rel a.up.up.up b.up.up b.up).imp ((U.rel a.up.up.up b.up.up b).imp (b.up.v.eq b.v))

theorem U.typed (a : T f) : U fun M s => Typed M (f M s) := by
  apply U.all; apply U.imp ((T.at 0).mem a.up)
  apply U.exR; apply U.exR
  exact (T.at 2).eq ((R.view (T.at 1)).v.ord (R.view (T.at 0)).v)
theorem U.total (a : T f) : U fun M s => Total M (f M s) := by
  apply U.allR; apply U.exR
  exact U.rel a.up.up (R.view (T.at 1)) (R.view (T.at 0))

theorem U.measure (a : T f) : U fun M s => MeasurePart M (f M s) := by
  let b := R.view (T.at.{u} 0)
  apply U.ex; apply U.exR; apply U.exR
  apply U.and (U.borel (T.at 2) b.up)
  apply U.and (U.small b)
  apply U.allR; apply U.allR
  exact (U.allOpen b.up.up b.up).neg.imp
    ((U.rel (T.at 4) b.up b).imp (U.rel a.up.up.up.up.up b.up b))

theorem U.category (a : T f) : U fun M s => CategoryPart M (f M s) := by
  let b := R.view (T.at.{u} 0)
  apply U.ex; apply U.exR; apply U.exR
  apply U.and (U.borel (T.at 2) b.up)
  apply U.and (U.dense b)
  apply U.allR; apply U.allR
  exact (U.allOpen b.up.up b.up).imp
    ((U.rel (T.at 4) b.up b).imp (U.rel a.up.up.up.up.up b.up b))

theorem U.instance821 (a : T f) : U fun M s => Instance821 M (f M s) :=
  (U.typed a).imp ((U.total a).imp ((U.measure a).and (U.category a)))

theorem relationFormula :
    ∃ φ : Formula, Scoped 1 φ ∧ ∀ (M : Model.{u}) (s : E M),
      φ.holds M.mem s ↔ Instance821 M (s 0) := by
  obtain ⟨φ,h⟩ := U.instance821 (T.at.{u} 0)
  exact ⟨ren (fun _ => 0) φ,ren_scoped _ _ (fun _ => Nat.zero_lt_succ _) _,
    fun M s => (ren_holds M s _ φ).trans (h _ _)⟩
end IU821FO.Uniform
