import IU13BNativeNumericGameProjection
import IU13BNativeActualLevyGameTrees

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode
open IU13B2.Dyadic.InternalTree.Loom IU13B1.Skipped IU13B1.Large
open IU11121.Forcing IU11121.Extension

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

def NumericGap (M : ZFCModel.{0}) (π i q S q' S' : M.obj) :=
  ∃ l r, real M l ∧ real M r ∧
    ¬NumericGame M π i q S l r ∧ ¬NumericGame M π i q' S' l r

def MissingBranch (M : ZFCModel.{0}) (π κ U W : M.obj) :=
  ∃ l r, real M l ∧ real M r ∧
    ¬GameTreeProjects M π κ U l r ∧ ¬GameTreeProjects M π κ W l r

def NumericOverlap (M : ZFCModel.{0}) (π i q S q' S' : M.obj) :=
  ∃ l r, real M l ∧ real M r ∧
    NumericGame M π i q S l r ∧ NumericGame M π i q' S' l r

def BothBranches (M : ZFCModel.{0}) (π κ U W : M.obj) :=
  ∃ l r, real M l ∧ real M r ∧
    GameTreeProjects M π κ U l r ∧ GameTreeProjects M π κ W l r

private def id_inclusion (M : ZFCModel.{0}) : Inclusion M M :=
  ⟨fun x => x,fun _ _ h => h,fun _ _ =>
    ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩⟩

theorem ground_numeric_game {π κ : M.obj} {P : M.obj → M.obj → Prop}
    (grid : Grid M π) (p : Two M P) (cap : M.sub M.omegaOne κ) :
    ∃ q S U, Pairing M q ∧ real M S ∧
      (∀ l r, real M l → real M r → (P l r ↔ NumericGame M π (M.succ M.two) q S l r)) ∧
      (∀ (E : ZFCModel.{0}) (e : Inclusion M E), E.sub E.omegaOne (e.j κ) →
        ∀ l r, (NumericGame E (e.j π) (e.j (M.succ M.two)) (e.j q) (e.j S) l r ↔
          GameTreeProjects E (e.j π) (e.j κ) (e.j U) l r)) := by
  obtain ⟨q,S,U,pa,rs,base,stable⟩ := numeric_game_tree_of_two grid p cap
  refine ⟨q,S,U,pa,rs,?_,stable⟩
  intro l r lr rr
  exact (base _ _ lr rr).trans (stable M (id_inclusion M) cap _ _).symm

/-- The two precise real-coded obstructions in the original δ-Levy
collapse, with the very same positive/negative projected trees. The
ground numeric gap and overlap are both actually impossible. This
does not infer their absence in the collapse. -/
theorem exact_numeric_levy_gap {δ κ B : M.obj}
    (wd : Woodin M δ) (below : M.mem M.omegaTwo δ) (dk : M.mem δ κ)
    (mk : IU13B1.Large.Measurable M κ)
    (pos : Two M (M.atPair B)) (neg : Two M (fun l r => ¬M.atPair B l r)) :
    ∃ π q S q' S' U W, Grid M π ∧ Pairing M q ∧ real M S ∧ Pairing M q' ∧ real M S' ∧
      ¬NumericGap M π (M.succ M.two) q S q' S' ∧
      ¬NumericOverlap M π (M.succ M.two) q S q' S' ∧
      (∀ l r, real M l → real M r →
        (GameTreeProjects M π κ U l r ↔ M.atPair B l r) ∧
        (GameTreeProjects M π κ W l r ↔ ¬M.atPair B l r)) ∧
      (∀ G (g : Generic (levyOrder M δ) G),
        let N := levyPresentation M δ
        let E := extension N g
        let e := checkInclusion N g
        (MissingBranch E (e.j π) (e.j κ) (e.j U) (e.j W) ↔
          NumericGap E (e.j π) (e.j (M.succ M.two)) (e.j q) (e.j S) (e.j q') (e.j S')) ∧
        (BothBranches E (e.j π) (e.j κ) (e.j U) (e.j W) ↔
          NumericOverlap E (e.j π) (e.j (M.succ M.two)) (e.j q) (e.j S) (e.j q') (e.j S'))) := by
  obtain ⟨π,grid⟩ := Cross.grid_exists M
  have cap := retained_ordinal_alphabet below dk mk
  obtain ⟨q,S,U,pa,rs,pg,pe⟩ := ground_numeric_game grid pos cap
  obtain ⟨q',S',W,pa',rs',ng,ne⟩ := ground_numeric_game grid neg cap
  refine ⟨π,q,S,q',S',U,W,grid,pa,rs,pa',rs',?_,?_,?_,?_⟩
  · rintro ⟨l,r,lr,rr,p,n⟩
    exact n ((ng _ _ lr rr).mp (fun hit => p ((pg _ _ lr rr).mp hit)))
  · rintro ⟨l,r,lr,rr,p,n⟩
    exact ((ng _ _ lr rr).mpr n) ((pg _ _ lr rr).mpr p)
  · intro l r lr rr
    exact ⟨((pe M (id_inclusion M) cap l r).symm.trans (pg _ _ lr rr).symm),
      ((ne M (id_inclusion M) cap l r).symm.trans (ng _ _ lr rr).symm)⟩
  · intro G g
    let E := extension (levyPresentation M δ) g
    let e := checkInclusion (levyPresentation M δ) g
    have ec := (levy_retains_alphabet wd.1 dk mk g).2
    constructor
    · exact exists_congr fun l => exists_congr fun r =>
        and_congr_right fun _ => and_congr_right fun _ =>
          and_congr (not_congr (pe E e ec l r).symm) (not_congr (ne E e ec l r).symm)
    · exact exists_congr fun l => exists_congr fun r =>
        and_congr_right fun _ => and_congr_right fun _ =>
          and_congr (pe E e ec l r).symm (ne E e ec l r).symm

end IU13B1.NativeProjection
