import IU13BSparseFilter

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU11121.Forcing.Syntax IU13B.ModelBT.Wadge.Projective.Candidate

def Downward (M : ZFCModel.{0}) (X : M.obj) :=
  ∀ i, M.mem i X → i = M.empty ∨ ∃ j, M.mem j X ∧ i = M.succ j

theorem thin (l : Downward M X) : M.sub X M.omega := by
  obtain ⟨D,d⟩ := M.cut X (M.env M.omega) (fun s => ¬M.mem (s 0) (s 1)) (by int16410)
  change ∀ i, M.mem i D ↔ M.mem i X ∧ ¬M.mem i M.omega at d
  intro j m
  by_contra n
  have t := (d j).mpr ⟨m,n⟩
  obtain ⟨i,h,w⟩ := M.laws.foundation D (fun y => M.laws.empty_spec _ (y ▸ t))
  obtain ⟨z,k⟩ := (d i).mp h
  apply k
  rcases l i z with e|⟨a,b,e⟩
  · exact e.symm ▸ M.laws.infinity.1.1
  rw [e]
  apply M.laws.infinity.1.2
  by_contra f
  exact w a (by rw [e]; exact (M.mem_succ _ _).mpr (.inr rfl)) ((d a).mpr ⟨b,f⟩)

theorem isZero (M : ZFCModel.{0}) (i : Nat) :
    Up M (fun s => s i = M.empty) := by
  have h : Up M (fun s => ∀ y, M.mem y (s i) → False) := by
    apply Up.all
    · apply Up.guard (atom M 0 (i+1))
      exact ⟨.bot,fun _ => Iff.rfl,fun _ _ _ _ a => a⟩
    exact fun _ t _ m _ k => t _ (m i) _ (not_imp.mp k).1
  exact h.congr fun _ => ⟨fun l => M.laws.ext _ _ fun _ =>
    iff_of_false (l _) (M.laws.empty_spec _), fun e _ => e.symm ▸ M.laws.empty_spec _⟩

theorem isNext (M : ZFCModel.{0}) (i j : Nat) :
    Up M (fun s => s i = M.succ (s j)) := by
  let φ := Formula.all (iffF (.mem 0 (i+1)) (either (.mem 0 (j+1)) (.eq 0 (j+1))))
  refine ⟨φ,?_,?_⟩
  · intro s
    unfold φ
    rw [Formula.holds]
    simp only [Syntax.holds_iff,holds_either]
    change (∀ y, M.mem y (s i) ↔ M.mem y (s j) ∨ y = s j) ↔ _
    exact ⟨fun h => M.laws.ext _ _ fun _ => (h _).trans (M.mem_succ _ _).symm,
      fun e y => e.symm ▸ M.mem_succ _ _⟩
  intro T tr s m h
  unfold φ at h
  rw [Candidate.Sat] at h
  simp only [sat_iffF,sat_either] at h
  change ∀ y, M.mem y T → (M.mem y (s i) ↔ M.mem y (s j) ∨ y = s j) at h
  apply M.laws.ext
  intro y
  rw [M.mem_succ]
  refine ⟨fun t => (h y (tr _ (m i) _ t)).mp t,fun k => (h y ?_).mpr k⟩
  exact k.elim (tr _ (m j) y) (fun e => e.symm ▸ m j)

end IU13B1.Sparse
