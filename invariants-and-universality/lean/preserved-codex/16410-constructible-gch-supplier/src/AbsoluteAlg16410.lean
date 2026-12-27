import AbsoluteOps16410

/-! Two inclusions for the generated algebra, with internal finite derivations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage

namespace Readback
variable {M : ZFCModel.{0}} {D : M.obj → Prop} {x y z f A B S T : M.obj}
def RankedOn (M : ZFCModel.{0}) (Z S f : M.obj) :=
  ∀ n, M.mem n M.omega → ∀ t, M.atPair f n t →
    t=M.empty ∨
    (∃ u, M.mem u (Z) ∧ ∃ v, M.mem v (Z) ∧
      (t=atom M true S u v ∨ t=atom M false S u v)) ∨
    (∃ i, M.mem i n ∧ ∃ u, M.atPair f i u ∧ ∃ j, M.mem j n ∧
      ∃ v, M.atPair f j v ∧ t=imp M S u v) ∨
    (∃ i, M.mem i n ∧ ∃ u, M.atPair f i u ∧ t=quant M S u u)

def Derives (M : ZFCModel.{0}) (D : M.obj → Prop) (Z S r : M.obj) :=
  ∃ f, D f ∧ RankedOn M Z S f ∧ ∃ n, M.mem n M.omega ∧ M.atPair f n r

def Built (M : ZFCModel.{0}) (D : M.obj → Prop) (Z S T : M.obj) :=
  (∃ x, M.mem x T ∧ x=M.empty) ∧
  (∀ u, M.mem u Z → ∀ v, M.mem v Z →
    (∃ t, M.mem t T ∧ t=atom M true S u v) ∧ (∃ t, M.mem t T ∧ t=atom M false S u v)) ∧
  (∀ u, M.mem u T → ∀ v, M.mem v T → ∃ t, M.mem t T ∧ t=imp M S u v) ∧
  (∀ u, M.mem u T → ∃ t, M.mem t T ∧ t=quant M S u u) ∧
  ∀ t, M.mem t T → Derives M D Z S t

namespace U
theorem ranked (Z S f : Nat) :
    U (fun M _ s => RankedOn M (s Z) (s S) (s f)) := by
  unfold RankedOn
  repeat first | apply U.zero | apply U.either | apply U.allNat | apply U.allAt
               | apply U.exIn | apply U.exAt | apply U.atomG | apply U.impG | apply U.quantG

theorem derives (Z S t : Nat) :
    U (fun M D s => Derives M D (s Z) (s S) (s t)) := by
  unfold Derives
  apply U.some;apply U.both;apply ranked;apply U.exNat;apply U.atp

theorem built (Z S T : Nat) :
    U (fun M D s => Built M D (s Z) (s S) (s T)) := by
  unfold Built
  repeat first | apply U.zero | apply U.both | apply U.allIn | apply U.exIn
               | apply U.atomG | apply U.impG | apply U.quantG | apply derives
end U

theorem generated (a : InL M A) (s : InL M S) (m : M.mem x (alg M A S)) :
    Derived M (InL M) A S x :=
  mem_derived (fun w _ _ h g => atom_inL w s (inL_down (terms_inL a) h)
    (inL_down (terms_inL a) g)) (fun _ _ => imp_inL s) (fun _ => quant_inL s) m

theorem alg_inL (a : InL M A) (s : InL M S) : InL M (alg M A S) := by
  apply Small.set_by_test (fun _ m => Ranked.output (generated a s m))
    ((U.derives 1 2 0).test M) (push ⟨_,terms_inL a⟩ (fun _ => ⟨_,s⟩))
  exact fun _ => ⟨generated a s,derived_mem⟩

theorem built_class (a : InL M A) (s : InL M S) :
    Built M (InL M) (terms M A) S (alg M A S) :=
  ⟨⟨_,empty_mem _ _ _,rfl⟩,fun _ u _ v =>
    ⟨⟨_,atom_mem _ true u v,rfl⟩,⟨_,atom_mem _ false u v,rfl⟩⟩,
    fun _ u _ v => ⟨_,imp_mem u v,rfl⟩,fun _ u => ⟨_,quant_mem u,rfl⟩,
    fun _ m => generated a s m⟩

theorem built_eq (h : Built M D (terms M A) S T) : T=alg M A S := by
  obtain ⟨⟨_,e,rfl⟩,a,b,c,d⟩ := h
  refine M.laws.ext _ _ fun t => ⟨fun m => derived_mem (d _ m),?_⟩
  apply Thin.alg_induct (P := fun x => M.mem x T) (by stage16410) e
  · intro w u v hu hv
    obtain ⟨⟨_,p,rfl⟩,⟨_,q,rfl⟩⟩ := a u hu v hv
    cases w
    · exact q
    exact p
  · intro u v hu hv
    obtain ⟨_,m,rfl⟩ := b u hu v hv
    exact m
  intro u hu
  obtain ⟨_,m,rfl⟩ := c u hu
  exact m
end Readback
end IU16410.Construct
