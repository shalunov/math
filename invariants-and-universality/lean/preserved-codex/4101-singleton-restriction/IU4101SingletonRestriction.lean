import IU4101SuccessorDigits

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101TwoSortStage IU4101ActualRankQueries IU4101MarkerOwnership
open IU4101ParentWordLift IU4101OrdinalWords IU4101RawPayload IU4102.Native Classical
noncomputable section
namespace IU4101SingletonRestriction
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 46000000
set_option maxRecDepth 14300
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def profile (M : Model.{u}) (n : N M) (d w : M.obj) :=
  IU311Internal.tab M n.v (fun j => if read M w j = d then (1 : N M).v else (0 : N M).v)

theorem profile_code {n : Γ → N M} {d w : Γ → M.obj} (dn : Num A n) (dd : V A d) (dw : V A w) :
    V A (fun x => profile M (n x) (d x) (w x)) :=
  IU311Internal.vTab dn.v (V.ite ((dw.up.rd (V.last A)).eq dd.up)
    (V.const (1 : N M).v) (V.const (0 : N M).v))

theorem profile_read (n : N M) (d w : M.obj) :
    IU311Internal.On M n.v (profile M n d w) ∧
    ∀ j, M.mem j n.v → (read M (profile M n d w) j = (1 : N M).v ↔ read M w j = d) := by
  obtain ⟨g,rd⟩ := IU311Internal.tab_spec n.v (V.ite ((V.const w).rd (V.root M) |>.eq (V.const d))
    (V.const (1 : N M).v) (V.const (0 : N M).v))
  refine ⟨g,fun j h => ?_⟩
  unfold profile
  rw [rd _ h]
  have no : (0 : N M).v ≠ (1 : N M).v := fun e => nz (N.ext e.symm)
  by_cases h : read M w j = d
  · simp [h]
  · simp [h,no]

def checkedProfile (P : RawPlan M) (B C E D : M.obj) (s r n : N M) (m w : M.obj) :=
  pick M.empty (fun v => ∃ d, Marker P B C E D s r d m ∧ v = profile M n d w)

theorem checked_profile_code (P : RawPlan M) (B C E : M.obj)
    {D m w : Γ → M.obj} {s r n : Γ → N M}
    (dD : V A D) (dm : V A m) (dw : V A w) (ds : Num A s) (dr : Num A r) (dn : Num A n) :
    V A (fun x => checkedProfile P B C E (D x) (s x) (r x) (n x) (m x) (w x)) := by
  unfold checkedProfile
  apply V.pick (V.const M.empty)
  apply IU823FO.D.ex
  let d := V.last A.up
  exact (marker_code P B C E dD.up.up d dm.up.up ds.up.up dr.up.up).and
    ((V.last A).up.eq (profile_code dn.up.up d dw.up.up))

theorem checked_profile_exact {P : RawPlan M} {B C E D d m w : M.obj} {s r n : N M}
    (sa : active P s) (ra : active P r) (sr : MarkStep P s r)
    (h : Marker P B C E D s r d m) :
    checkedProfile P B C E D s r n m w = profile M n d w := by
  apply pick_spec ⟨d,h,rfl⟩
  rintro v ⟨e,h',rfl⟩
  have same := (separate_marker_owners sa sa ra sr sr h h').2
  rw [same]

/-- The finite bank of true singleton markers of a prescribed lower
    word already distinguishes it from every other lower word with the
    same label length. Internal positions, which may be nonstandard,
    are kept in order and repetitions are not collapsed. -/
theorem singleton_word_separates {P : RawPlan M} {B C E D u v : M.obj} {s r n : N M}
    (sa : active P s) (ra : active P r) (sr : MarkStep P s r)
    (hu : Word (Alphabet P B C E D s) n u) (hv : Word (Alphabet P B C E D s) n v) :
    ∃ W, Word (Alphabet P B C E D r) n W ∧
      ((∀ j, M.mem j n.v →
        checkedProfile P B C E D s r n (read M W j) u =
          checkedProfile P B C E D s r n (read M W j) v) ↔ u = v) := by
  obtain ⟨F,gF,_,rf⟩ := marker_graph sa ra sr (B:=B) (C:=C) (E:=E) (D:=D)
  let W := IU311Internal.act M F n.v u
  have a := IU311Internal.act_spec F n.v u
  have x (j : M.obj) (h : M.mem j n.v) : IU4102.val F (read M u j) (read M W j) := by
    rw [a.2 j h]
    exact legal_read_old gF (hu.2 j h)
  refine ⟨W,⟨a.1,fun j h => (IU4103.typed gF (x j h)).2⟩,?_⟩
  constructor
  · intro check
    apply IU311Internal.On.ext hu.1 hv.1
    intro j hj
    have witness := (rf _ _).mp (x j hj)
    have e := check j hj
    rw [checked_profile_exact sa ra sr witness,checked_profile_exact sa ra sr witness] at e
    have y := (profile_read n (read M u j) u).2 j hj
    have z := (profile_read n (read M u j) v).2 j hj
    exact (z.mp (e ▸ y.mpr rfl)).symm
  · rintro rfl
    intro j _
    rfl

/-- The whole-alphabet singleton scheme can use only those genuine
    letters already visible in the selected lower word. -/
theorem distinct_lower_words_separated {P : RawPlan M} {B C E D u v : M.obj} {s r n : N M}
    (sa : active P s) (ra : active P r) (sr : MarkStep P s r)
    (hu : Word (Alphabet P B C E D s) n u) (hv : Word (Alphabet P B C E D s) n v)
    (ne : u ≠ v) :
    ∃ W j, Word (Alphabet P B C E D r) n W ∧ M.mem j n.v ∧
      checkedProfile P B C E D s r n (read M W j) u ≠ checkedProfile P B C E D s r n (read M W j) v := by
  obtain ⟨W,g,sep⟩ := singleton_word_separates sa ra sr hu hv
  have miss : ¬ ∀ j, M.mem j n.v →
      checkedProfile P B C E D s r n (read M W j) u = checkedProfile P B C E D s r n (read M W j) v :=
    fun h => ne (sep.mp h)
  refine ⟨W,?_⟩
  apply Classical.byContradiction
  intro no
  apply miss
  intro j hj
  exact Classical.byContradiction (fun h => no ⟨j,g,hj,h⟩)

end IU4101SingletonRestriction
