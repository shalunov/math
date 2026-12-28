import IU4102GoodCompletions
import IU4102MeetTrials
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- A common test on completed streams, with both requirements enforced
on the overlap of the two sections. Only its sections need to be good. -/
theorem jointGoodSection (H : ZF V) {w S x y U W : V} (hw : omega w)
    (hx : ∃ T, RealTests w T ∧ ∀ l b, maps l w w → Passes w T l → FixedHead w x S l b → b ∈ U)
    (hy : ∃ T, RealTests w T ∧ ∀ l b, maps l w w → Passes w T l → FixedHead w y S l b → b ∈ W) :
    ∃ D, GoodSection w S D x ∧ GoodSection w S D y ∧
      (∀ l b, FixedHead w x S l b → Passes w D b → b ∈ U) ∧
      (∀ l b, FixedHead w y S l b → Passes w D b → b ∈ W) := by
  obtain ⟨A,ga,left⟩ := hx
  obtain ⟨B,gb,right⟩ := hy
  obtain ⟨T,gt,e⟩ := intersectTests H hw ga gb
  obtain ⟨R,real⟩ := graphSpace H w w
  obtain ⟨Z,ez⟩ := sep H R (fun b =>
      (∀ r, FixedHead w x S r b → b ∈ U) ∧ (∀ r, FixedHead w y S r b → b ∈ W))
    (both (.all (.imp (fixedHeadF 2 4 3 0 1) (.mem 1 6)))
      (.all (.imp (fixedHeadF 2 5 3 0 1) (.mem 1 7))))
    (push w (push S (push x (push y (push U fun _ => W)))))
    (by intro; simp only [andS,sat,fixedHeadS,push])
  obtain ⟨D,_,ed⟩ := constantGraph (A := el w) (B := fun _ => True) (c := Z)
    H ⟨w,fun _ => Iff.rfl⟩ trivial
  have read (b : V) : Passes w D b ↔ b ∈ Z := by
    refine ⟨?_,fun h i hi => ⟨Z,(ed i Z).mpr ⟨hi,rfl⟩,h⟩⟩
    intro ok
    obtain ⟨i,iw,_⟩ := hw.1.1
    obtain ⟨C,ic,bc⟩ := ok i iw
    exact ((ed i C).mp ic).2 ▸ bc
  have good (h : V) : GoodSection w S D h := by
    refine ⟨T,gt,?_⟩
    intro l b gl ok p
    have splice {u r : V} (q : FixedHead w u S r b) : FixedHead w u S l b :=
      ⟨p.1,fun n v => (q.2 n v).trans (or_congr Iff.rfl
        (and_congr_right fun ns => (q.tail ns v).symm.trans (p.tail ns v)))⟩
    obtain ⟨a,c⟩ := (e l).mp ok
    exact (read b).mpr ((ez b).mpr ⟨(real b).mpr p.1,fun _ q => left l b gl a (splice q),
      fun _ q => right l b gl c (splice q)⟩)
  exact ⟨D,good x,good y,fun l b p ok => ((ez b).mp ((read b).mp ok)).2.1 l p,
    fun l b p ok => ((ez b).mp ((read b).mp ok)).2.2 l p⟩

end IU4102.Native
