import IU13BMountPatternRules
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Frame.Uniform IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Pattern
set_option maxHeartbeats 37000000
set_option maxRecDepth 16000
variable {V : ZFCModel.{0}} {P Raw k X F N Var Global : V.obj}
variable {T T' : V.obj → V.obj → V.obj → Prop} {D D' : V.obj → Prop}

variable (R : Stock V P Raw k X F N Var Global)
include R

theorem negate (a : Single V Raw k X F N T D) :
    Single V Raw k X F N (fun m U g => ¬ T m U g) D :=
  (implies R a (falsity R)).change (fun _ _ _ _ _ _ _ => Iff.rfl)
    (fun _ _ h => h.elim id False.elim)

theorem conjoin (a : Single V Raw k X F N T D) (b : Single V Raw k X F N T' D') :
    Single V Raw k X F N (fun m U g => T m U g ∧ T' m U g) (fun j => D j ∨ D' j) :=
  (negate R (implies R a (negate R b))).change (fun _ _ _ _ _ _ _ =>
    ⟨fun h => ⟨Classical.byContradiction (fun n => h (fun x _ => n x)),
        Classical.byContradiction (fun n => h (fun _ y => n y))⟩,
      fun h k => k h.1 h.2⟩) (fun _ _ h => h)

theorem quantify {A : V.obj → Prop} (a : Single V Raw k X F N T D)
    (B : V.obj → V.obj → V.obj → V.obj → Prop)
    (sem : ∀ U S, V.atPair X U S → ∀ r, V.mem r N → ∀ g, V.Map g V.omega U → ∀ x, V.mem x U →
      ∀ f, V.Map f V.omega U → Shift V g f x → (T r U f ↔ B r U g x))
    (free : ∀ j, V.mem j V.omega → D (V.succ j) → A j) :
    Single V Raw k X F N (fun r U g => ∀ x, V.mem x U → B r U g x) A := by
  apply (universal R a).change _ free
  intro U S us r rn g gm
  refine forall_congr' (fun x => imp_congr_right (fun xu => ⟨?_,?_⟩))
  · rintro ⟨f,fm,s,u⟩
    exact (sem U S us r rn g gm x xu f fm s).mp u
  · intro b
    obtain ⟨f,fm,s⟩ := shift_exists gm xu
    exact ⟨f,fm,s,(sem U S us r rn g gm x xu f fm s).mpr b⟩

theorem exists_one {A : V.obj → Prop} (a : Single V Raw k X F N T D)
    (B : V.obj → V.obj → V.obj → V.obj → Prop)
    (sem : ∀ U S, V.atPair X U S → ∀ r, V.mem r N → ∀ g, V.Map g V.omega U → ∀ x, V.mem x U →
      ∀ f, V.Map f V.omega U → Shift V g f x → (T r U f ↔ B r U g x))
    (free : ∀ j, V.mem j V.omega → D (V.succ j) → A j) :
    Single V Raw k X F N (fun r U g => ∃ x, V.mem x U ∧ B r U g x) A := by
  have t := quantify R (negate R a) (fun r U g x => ¬ B r U g x)
    (fun _ _ us _ rn _ gm _ xu _ fm sh => not_congr (sem _ _ us _ rn _ gm _ xu _ fm sh)) free
  apply (negate R t).change _ (fun _ _ h => h)
  intro U S us r rn g gm
  constructor
  · exact fun h => Classical.byContradiction fun a => h fun x xu b => a ⟨x,xu,b⟩
  exact fun ⟨x,xu,b⟩ h => h x xu b

end Arena.Policies.NodeCode.Pattern
end IU13B1.Neeman
