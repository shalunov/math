import DropJump
import Growth
import GroundCount

open Set Filter Function Cardinal Pins
namespace IU355

theorem virtual_mono {A D : Type} [MeasurableSpace A] [MeasurableSpace D]
    [StandardBorelSpace A] [StandardBorelSpace D] {R : Setoid A} {S : Setoid D}
    (r : Borel R) (s : Borel S) (h : Red R S) : vCard.{0,0} R ≤ vCard.{0,0} S := by
  obtain ⟨f,m,e⟩ := h
  obtain ⟨c⟩ := has_catalogue.{0,0} (F := R) r
  obtain ⟨d⟩ := has_catalogue.{0,0} (F := S) s
  let push (a : Virtual.{0,0} R) : Virtual.{0,0} S :=
    ⟨a.P,fun z => f (a.t z),a.name.comp m,a.stable.mono fun _ hz => (e _ _).mpr hz⟩
  rw [c.v_eq r,d.v_eq s]
  choose g hg using fun i => d.total (push (c.rep i))
  apply mk_le_of_injective (f := g)
  intro i j he
  have hi := hg i
  rw [he] at hi
  have eq := virtual_trans (F := S) s hi (hg j).flip
  exact c.sep i j (eq.mono fun _ hz => (e _ _).mp hz)

theorem strict_jump : ¬ Red J2 J1 := by
  have zero : Borel J0 := measurableSet_eq_fun measurable_fst measurable_snd
  have base : ℵ₀ ≤ vCard.{0,0} J0 := by
    rw [equality_virtual]
    exact (cantor _).le
  have one : ℵ₀ ≤ vCard.{0,0} J1 := by
    rw [first_jump,(exact_growth (F := J0) zero base).1]
    exact base.trans (cantor _).le
  intro h
  have bound := virtual_mono (R := jump J1) (S := J1) (meas_jump J1 mJ1) mJ1 h
  rw [(exact_growth (F := J1) mJ1 one).1] at bound
  exact (cantor _).not_ge bound

end IU355
#print axioms IU355.virtual_mono
#print axioms IU355.strict_jump
