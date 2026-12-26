import HeadFair

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}

variable {S : Setoid (R M)} {hS : Internal Z S}

/-- One internal splice. The set F is coded by its finite range. -/
def splice (F : Finset I) (r s : Samples A) : Samples A where
  fn i := if i ∈ F then r i else s i
  coded := by
    have h : D A.toBox (fun i => i ∈ F) := by
      refine ⟨_,finite_code F A.c A.toBox.mem Z,fun i => ?_⟩
      rw [ZFSet.mem_range]
      exact ⟨fun ⟨j,hj⟩ => A.inj hj ▸ j.property,fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
    apply V.of_def (r:=fun i => if i ∈ F then r i else s i) (reals Z).toBox
    let B := (reals Z).toBox
    have a := (V.snd A.toBox B).eq (r.coded.up B)
    have b := (V.snd A.toBox B).eq (s.coded.up B)
    apply (((h.up B).and a).or ((h.up B).not.and b)).congr
    intro p
    by_cases hp : p.1 ∈ F <;> simp [hp,B]

theorem splice_draw (a r s t : Samples A) (F : Finset I)
    (h : ∀ i ∈ F, actualDegree (MissingMass.join ((a i).val,(r i).val)) =
      actualDegree (MissingMass.join ((a i).val,(s i).val))) :
    draw a (splice F r t) = draw a (splice F s t) := by
  apply map_ext
  intro i
  apply original_inj
  rw [draw_original,draw_original]
  by_cases hi : i ∈ F
  · change actualDegree (MissingMass.join ((a i).val,(if i ∈ F then r i else t i).val)) =
      actualDegree (MissingMass.join ((a i).val,(if i ∈ F then s i else t i).val))
    rw [ite_eq_left hi,ite_eq_left hi]
    exact h i hi
  · change actualDegree (MissingMass.join ((a i).val,(if i ∈ F then r i else t i).val)) =
      actualDegree (MissingMass.join ((a i).val,(if i ∈ F then s i else t i).val))
    rw [ite_eq_right hi,ite_eq_right hi]

def listed (f : Output A hS) (a r : Samples A) (u : R M) :=
  IU1082.real u.val ∈ cell S (f (draw a r))

/-- The conditional list is defined by testing each actual real of M.
It does not require a coded simultaneous choice of representatives. -/
def conditional (e : Numbering A) (a : Samples A) (f : Output A hS)
    (m : Mode) (F : Finset I) (r : Samples A) (u : R M) :=
  Typically e m fun t => listed f a (splice F r t) u

theorem entire (e : Numbering A) (a : Samples A) (f : Output A hS)
    (m : Mode) (F : Finset I) (r : Samples A) {u : R M}
    (hu : conditional e a f m F r u) (v : R M) :
    conditional e a f m F r v ↔ S v u := by
  constructor
  · intro hv
    obtain ⟨_,tv,tu⟩ := common e m hv hu
    exact Quotient.exact (((cell_iff v).mp tv).trans ((cell_iff u).mp tu).symm)
  · intro h
    obtain ⟨w,hw,p⟩ := hu
    exact ⟨w,hw,fun s hs => (cell_iff v).mpr
      ((Quotient.sound h).trans ((cell_iff u).mp (p s hs)))⟩

/-- The retention assertion still to derive for an infinite internal index set.
The geometry on the fillers is the same as on the original arrays. -/
def Capture (e : Numbering A) (a : Samples A) (f : Output A hS) (m : Mode) :=
  ∃ F : Finset I, Typically e m fun r =>
    ∃ u : R M, listed f a r u ∧ conditional e a f m F r u

/-- A common filler in M gives agreement even with distinct raw heads
that represent the same retained degrees. The answer has its own M-graph. -/
theorem of_capture (e : Numbering A) (a : Samples A) (f : Output A hS)
    (m : Mode) (h : Capture e a f m) : Head e a f m := by
  obtain ⟨F,w,hw,p⟩ := h
  apply reflectHead e a f m F w hw
  intro r s hr hs he
  obtain ⟨u,hu,cu⟩ := p r hr
  obtain ⟨v,hv,cv⟩ := p s hs
  obtain ⟨t,tu,tv⟩ := common e m cu cv
  have tr := (cell_iff u).mp tu
  rw [splice_draw a r s t F he] at tr
  exact ⟨u,hu,(cell_iff u).mpr
    ((tr.trans ((cell_iff v).mp tv).symm).trans ((cell_iff v).mp hv))⟩

end InternalRHead
