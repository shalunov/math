import AbsoluteValues16410
import RankedAlg16410

/-! Exact graphs and constructibility of the public cylinder operations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage

namespace Readback
variable {M : ZFCModel.{0}} {D : M.obj → Prop} {x y z f A B S T : M.obj}

namespace U
theorem zeroVal (z f : Nat) : U (fun M _ s => s z=M.ev (s f) M.empty) := by
  have p : U (fun M D s => ∃ x, D x ∧ x=M.empty ∧ s z=M.ev (s f) x) := by
    apply U.some;apply U.both;apply zero;apply ev
  exact p.congr fun _ _ h _ _ => ⟨fun ⟨_,_,rfl,e⟩ => e,fun e => ⟨_,h.zero,rfl,e⟩⟩

theorem valRel (w : Bool) (i u v : Nat) :
    U (fun M _ s => if w then val M (s i) (s u)=val M (s i) (s v)
      else M.mem (val M (s i) (s u)) (val M (s i) (s v))) := by
  have p : U (fun M D s => ∃ x, D x ∧ ∃ y, D y ∧ x=val M (s i) (s u) ∧
      y=val M (s i) (s v) ∧ (if w then x=y else M.mem x y)) := by
    apply U.some;apply U.some;apply U.both;apply valG;apply U.both;apply valG
    cases w
    · apply U.mem
    apply U.eq
  exact p.congr fun _ _ h _ b => ⟨fun ⟨_,_,_,_,rfl,rfl,e⟩ => e,
    fun e => ⟨_,h.valIn (b _) (b _),_,h.valIn (b _) (b _),rfl,rfl,e⟩⟩

theorem mAtom (w : Bool) (i S u v : Nat) :
    U (fun M _ s => M.mem (s i) (atom M w (s S) (s u) (s v))) :=
  ((U.mem i S).both (valRel w i u v)).congr fun M _ _ _ _ => (atom_iff M w _ _ _ _).symm

theorem mImp (i S u v : Nat) : U (fun M _ s => M.mem (s i) (Construct.imp M (s S) (s u) (s v))) :=
  ((U.mem i S).both ((U.mem i u).imp (U.mem i v))).congr fun M _ _ _ _ => (imp_iff M _ _ _ _).symm

theorem mQuant (i S u : Nat) : U (fun M _ s => M.mem (s i) (quant M (s S) (s u) (s u))) := by
  have p : U (fun M _ s => M.mem (s i) (s S) ∧
      ∀ x, M.mem x (s S) → shift M (s i) x → M.mem x (s u)) := by
    apply U.both;apply U.mem;apply U.allIn;apply U.imp;apply shiftG;apply U.mem
  exact p.congr fun M _ _ _ _ => (quant_iff M _ _ _ _).symm

theorem setGraph (z : Nat) {g : ∀ M : ZFCModel.{0}, (Nat → M.obj) → M.obj}
    (d : U (fun M _ s => M.mem (s 0) (g M (fun k => s (k+1)))))
    (closed : ∀ (M : ZFCModel.{0}) D, World M D → ∀ s : Nat → M.obj, (∀ i, D (s i)) →
      ∀ x, M.mem x (g M s) → D x) :
    U (fun M _ s => s z=g M s) := by
  have p : U (fun M D s => ∀ x, D x → (M.mem x (s z) ↔ M.mem x (g M s))) := by
    apply U.every;apply U.iff;apply U.mem;exact d
  exact p.congr fun M D h s b =>
    ⟨fun q => M.laws.ext _ _ fun x => ⟨fun m => (q _ (h.down (b _) m)).mp m,
      fun m => (q _ (closed M D h s b _ m)).mpr m⟩,fun e _ _ => by rw [e]⟩

theorem atomG (w : Bool) (z S u v : Nat) :
    U (fun M _ s => s z=Construct.atom M w (s S) (s u) (s v)) := by
  apply setGraph
  · apply mAtom
  intro M D h s b x m
  exact h.down (b S) ((atom_iff M w _ _ _ _).mp m).1

theorem impG (z S u v : Nat) :
    U (fun M _ s => s z=Construct.imp M (s S) (s u) (s v)) := by
  apply setGraph
  · apply mImp
  intro M D h s b x m
  exact h.down (b S) ((imp_iff M _ _ _ _).mp m).1

theorem quantG (z S u : Nat) :
    U (fun M _ s => s z=Construct.quant M (s S) (s u) (s u)) := by
  apply setGraph
  · apply mQuant
  intro M D h s b x m
  exact h.down (b S) ((quant_iff M _ _ _ _).mp m).1
end U

variable {u v R : M.obj}
theorem atom_inL (w : Bool) (hS : InL M S) (hu : InL M u) (hv : InL M v) :
    InL M (atom M w S u v) := by
  apply Small.set_by_test (fun _ m => inL_down hS ((atom_iff M w S u v _).mp m).1)
    ((U.mAtom w 0 1 2 3).test M)
    (push ⟨S,hS⟩ (push ⟨u,hu⟩ (fun _ => ⟨v,hv⟩)))
  exact fun _ => Iff.rfl

theorem imp_inL (hS : InL M S) (hu : InL M u) (hv : InL M v) :
    InL M (imp M S u v) := by
  apply Small.set_by_test (fun _ m => inL_down hS ((imp_iff M S u v _).mp m).1)
    ((U.mImp 0 1 2 3).test M)
    (push ⟨S,hS⟩ (push ⟨u,hu⟩ (fun _ => ⟨v,hv⟩)))
  exact fun _ => Iff.rfl

theorem quant_inL (hS : InL M S) (hu : InL M u) :
    InL M (quant M S u u) := by
  apply Small.set_by_test (fun _ m => inL_down hS ((quant_iff M S u u _).mp m).1)
    ((U.mQuant 0 1 2).test M)
    (push ⟨S,hS⟩ (fun _ => ⟨u,hu⟩))
  exact fun _ => Iff.rfl
end Readback
end IU16410.Construct
