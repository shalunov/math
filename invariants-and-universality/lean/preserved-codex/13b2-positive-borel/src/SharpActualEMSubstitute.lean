import SharpActualEMName
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A x y P r : V.obj} {w v : Nat → V.obj}

/-- A single substitution formula, uniform over the actual levels.
The map of parameters can be infinite. Only the ordinary test is
compiled here, and the decoded body is kept untouched. -/
theorem sharp_actual_em_substitute (φ : Formula) (k : Nat)
    (t : Nat → (Nat → V.obj) → V.obj) (h : ∀ n, sharpEMTermName V A w k (t n)) :
    ∃ p : Formula, ∀ U, SharpEMNameDomain V A w U → ∀ s : Nat → V.obj,
      (∀ i, V.mem (s i) U) → s k = A →
      (sharpClassSat V.mem (fun b => V.mem b U) s p ↔
        sharpClassSat V.mem (fun b => V.mem b U) (fun i => t i s) φ) := by
  induction φ generalizing k t with
  | eq i j => exact (h i).atom (h j) (.eq 1 0)
  | mem i j => exact (h i).atom (h j) (.mem 1 0)
  | bot => exact ⟨.bot,fun _ _ _ _ _ => Iff.rfl⟩
  | imp _ _ ip iq =>
    obtain ⟨p,rp⟩ := ip k t h
    obtain ⟨q,rq⟩ := iq k t h
    exact ⟨.imp p q,fun U d s hs sk => imp_congr (rp U d s hs sk) (rq U d s hs sk)⟩
  | all a ih =>
    let u := push (fun s : Nat → V.obj => s 0) (fun n s => t n (s ∘ Nat.succ))
    have names (n : Nat) : sharpEMTermName V A w (k+1) (u n) := by
      cases n with
      | zero => exact sharpEMTermName.slot V A w _ _
      | succ i => exact (h i).shift
    obtain ⟨p,hp⟩ := ih _ u names
    refine ⟨.all p,?_⟩
    intro U d s hs sk
    have test (z : V.obj) (zu : V.mem z U) :
        sharpClassSat V.mem (fun b => V.mem b U) (push z s) p ↔
        sharpClassSat V.mem (fun b => V.mem b U) (push z (fun i => t i s)) a := by
      have e : (fun i => u i (push z s)) = push z (fun i => t i s) := by
        funext i
        cases i <;> rfl
      rw [← e]
      apply hp U d _ _ sk
      intro i
      cases i with
      | zero => exact zu
      | succ i => exact hs i
    exact ⟨fun l z zu => (test _ zu).mp (l z zu),fun l z zu => (test _ zu).mpr (l z zu)⟩

theorem sharp_actual_em_substitute_one (φ : Formula) (h : ∀ n, sharpEMName V A w (v n)) :
    ∃ p : Formula, ∀ U, SharpEMNameDomain V A w U → ∀ z, V.mem z U →
      (sharpClassSat V.mem (fun b => V.mem b U) (push z (V.env A)) p ↔
        sharpClassSat V.mem (fun b => V.mem b U) (push z v) φ) := by
  let t := push (fun s : Nat → V.obj => s 0) (fun i _ => v i)
  have ht (n : Nat) : sharpEMTermName V A w 1 (t n) := by
    cases n with
    | zero => exact sharpEMTermName.slot V A w _ _
    | succ i => exact (h i).term _
  obtain ⟨p,hp⟩ := sharp_actual_em_substitute φ _ _ ht
  refine ⟨p,?_⟩
  intro U d z zu
  have e : (fun n => t n (push z (V.env A))) = push z v := by
    funext i
    cases i <;> rfl
  rw [← e]
  apply hp U d _ _ rfl
  intro i
  cases i with
  | zero => exact zu
  | succ i => exact d.mark

end IU13B2.Dyadic.InternalTree.Loom
