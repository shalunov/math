import SharpActualEMSilverTrials
import SharpActualEMOmegaHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Common to both realizing levels. The mark is the only parameter
we reserve a slot for in the comparison. -/
structure SharpEMNameDomain (V : ZFCModel.{0}) (A : V.obj) (w : Nat → V.obj)
    (U : V.obj) : Prop where
  tr : V.isTrans U
  cl : SharpEMMountClosure V U
  mark : V.mem A U
  omega : V.mem V.omega U
  slots : ∀ n, V.mem (w n) U

def sharpEMName (V : ZFCModel.{0}) (A : V.obj) (w : Nat → V.obj) (y : V.obj) :=
  (∀ U, SharpEMNameDomain V A w U → V.mem y U) ∧
    ∃ p : Formula, ∀ U, SharpEMNameDomain V A w U → ∀ z, V.mem z U →
      (sharpClassSat V.mem (fun b => V.mem b U) (push z (V.env A)) p ↔ z = y)

def sharpEMTermName (V : ZFCModel.{0}) (A : V.obj) (w : Nat → V.obj)
    (k : Nat) (f : (Nat → V.obj) → V.obj) :=
  ∃ p : Formula, ∀ U, SharpEMNameDomain V A w U → ∀ s : Nat → V.obj,
    (∀ i, V.mem (s i) U) → s k = A → V.mem (f s) U ∧
      ∀ z, V.mem z U →
        (sharpClassSat V.mem (fun b => V.mem b U) (push z s) p ↔ z = f s)

variable {V : ZFCModel.{0}} {A y : V.obj} {w : Nat → V.obj}
  {k : Nat} {f g : (Nat → V.obj) → V.obj}

theorem sharpEMTermName.slot (V : ZFCModel.{0}) (A : V.obj) (w : Nat → V.obj) (k j : Nat) :
    sharpEMTermName V A w k (fun s => s j) :=
  ⟨.eq 0 (j+1),fun _ _ _ hs _ => ⟨hs j,fun _ _ => Iff.rfl⟩⟩

theorem sharpEMName.term (hy : sharpEMName V A w y) (k : Nat) :
    sharpEMTermName V A w k (fun _ => y) := by
  obtain ⟨cover,p,read⟩ := hy
  let r := push 0 (fun _ => k+1)
  refine ⟨sharpRename r p,fun U d s _ sk => ⟨cover U d,?_⟩⟩
  intro z zu
  have e : push z s ∘ r = push z (V.env A) := by
    funext n
    cases n with
    | zero => rfl
    | succ i => exact sk
  rw [sharp_actual_em_rename_sat,e]
  exact read U d z zu

theorem sharpEMTermName.shift (hf : sharpEMTermName V A w k f) :
    sharpEMTermName V A w (k+1) (fun s => f (s ∘ Nat.succ)) := by
  obtain ⟨p,read⟩ := hf
  let r := push 0 (fun i => i+2)
  refine ⟨sharpRename r p,?_⟩
  intro U d s hs sk
  obtain ⟨fu,h⟩ := read U d (s ∘ Nat.succ) (fun i => hs _) sk
  refine ⟨fu,?_⟩
  intro z zu
  have e : push z s ∘ r = push z (s ∘ Nat.succ) := by
    funext n
    cases n <;> rfl
  rw [sharp_actual_em_rename_sat,e]
  exact h z zu

theorem sharpEMTermName.atom (hf : sharpEMTermName V A w k f)
    (hg : sharpEMTermName V A w k g) (a : Formula) :
    ∃ p : Formula, ∀ U, SharpEMNameDomain V A w U → ∀ s : Nat → V.obj,
      (∀ i, V.mem (s i) U) → s k = A →
      (sharpClassSat V.mem (fun b => V.mem b U) s p ↔
        sharpClassSat V.mem (fun b => V.mem b U) (push (g s) (push (f s) s)) a) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg.shift
  refine ⟨emEx (emAnd p (emEx (emAnd q a))),?_⟩
  intro U d s hs sk
  obtain ⟨fu,fp⟩ := hp _ d s hs sk
  have fs (i : Nat) : V.mem (push (f s) s i) U := by
    cases i with
    | zero => exact fu
    | succ i => exact hs i
  obtain ⟨gu,gq⟩ := hq _ d _ fs sk
  exact (sharp_actual_em_selector_probe V.mem _ s p (f s) fu ((fp _ fu).mpr rfl)
    (fun z zu => (fp z zu).mp) _).trans
      (sharp_actual_em_selector_probe V.mem _ _ q (g s) gu ((gq _ gu).mpr rfl)
        (fun z zu => (gq z zu).mp) a)

end IU13B2.Dyadic.InternalTree.Loom
