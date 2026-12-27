import IU881BlockLaws
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

variable (T₁ : Motion l m) (L₁ : N M → N M)

def actionComparison :=
  (∀ x, degree (join d.p x) = degree (join d.p (T₁.go x))) ∧
  (∀ E, M.mem E (ActualBorel M) → M.mem (T₁.pull E) (ActualBorel M) ∧ read M d.μ (T₁.pull E) = read M d.μ E) ∧
  actsOnTags T₁ L₁ ∧
  (∀ E : N M → M.obj, (∀ v, star (width M m) v → M.mem (E v) (ActualBorel M)) →
    tagMass d m (fun v => T₁.pull (E (L₁ v))) = tagMass d m E) ∧
  labelled (bank d T₁) (label d T₁) ∧ labelled (bank d T₁.inv) (label d T₁.inv) ∧
  (∀ k a c, Level (start l m k) a → belowWord m a c → ∀ E, M.mem E (ActualBorel M) →
    UnitRail M (transformed d T₁ a c) ∧ railIntegral (transformed d T₁ a c) d.μ (otherHistory d T₁ a E) =
      read M d.μ (otherHistory d T₁ c E)) ∧
  fullEvent M d.μ (commonSet d T₁) ∧
  ∀ x : Real M, M.mem x.v (commonSet d T₁) →
    leastProgram d T₁ (label d T₁ x) x ∧
    leastProgram d T₁.inv (label d T₁.inv (T₁.go x)) (T₁.go x) ∧
    (∀ k c, belowWord m (Cyl x (start l m k)) c →
      chosen d T₁ (Cyl x (start l m k)) c x =
      chosen d T₁.inv (Cyl (T₁.go x) (start l m k)) (T₁.image c) (T₁.go x)) ∧
    (∀ v, star (width M m) v → ∀ k, taggedPrice d l m (L₁ v) k (T₁.go x) =
      transformed d T₁ (Cyl x (start l m k)) (neighbor l m v k x) x) ∧
    CutSummable M (loss d T₁ x) ∧ CutSummable M (motionLoss d T₁ L₁ x)

theorem action_comparison (ad : AD M) (g : ∀ x, degree (join d.p x) = degree (join d.p (T₁.go x)))
    (h : actsOnTags T₁ L₁) : actionComparison d T₁ L₁ := by
  have e : eligible d T₁ := ⟨IU882.C M,⟨(actualBorel_sigma _).2.1,d.m.1.2.2.1⟩,fun x _ => g x⟩
  refine ⟨g,fun _ => T₁.law d.m,h,fun _ => tagged_measure d T₁ L₁ h,bank_labels d T₁,bank_labels d T₁.inv,
    fun _ _ _ y z _ => other_test d T₁ ad y z,common_full d T₁ ad e,fun x t => ?_⟩
  have y := ((tapeMeet_spec _ _ _).mp t).1
  have s := motion_series d T₁ ad e x t
  refine ⟨joint_program d T₁ x y,joint_program d T₁.inv _ ((joint_inv d T₁ x).mpr y),
    fun k c v => ?_,fun _ z => tag_readback d T₁ (h.1 _ z).2 x,s,
    motion_loss_series d T₁ L₁ h x ⟨t,s,fun _ _ a => tag_series d T₁ ad e a x t⟩⟩
  rw [← T₁.image_cyl x k]
  exact agreement d T₁ ad e x t (k:=k) ⟨x,rfl⟩ v (own _ _)

def generatorLaws (l : N M) (z : 0 < width M m) :=
  (∀ n : N M, n < l → actionComparison d (prefixFlip l n z) id) ∧
  (∀ (r : N M), r < width M m → ∀ (t : N M) (v : t = 0 ∨ t = 1),
    actionComparison d (translation l (plus l r) z v) id) ∧
  ∀ (r : N M) (p : r < width M m) (s : N M) (q : s < width M m) (e : r ≠ s)
    (t : N M) (v : t = 0 ∨ t = 1),
    actionComparison d (signedShear (offsets l p q e) v) (tagMap (width M m) r s)

theorem generator_laws (ad : AD M) (l : N M) (z : 0 < width M m) : generatorLaws d l z :=
  ⟨fun n h => action_comparison d _ _ ad (flip_join_degree d.p n) (prefix_acts h z),
    fun _ h _ v => action_comparison d _ _ ad (fun x => translation_degree _ z v x d.p)
      (translation_acts l h z v),
    fun _ p _ q e _ v => action_comparison d _ _ ad (fun x => shear_degree (offsets l p q e) v x d.p)
      (shear_acts l p q e v)⟩

def blockComparison :=
  eventKernel d ∧
  (∀ m : Nat, tables (raw d m) ∧
    (∀ X, M.mem X (ActualBorel M) → ∀ j, historyLaws d X j m) ∧
    ∀ l, tables (taggedPrice d l m) ∧
      ∀ z : 0 < width M m, generatorLaws d l z ∧
        ∀ J I, labelled J I → rosterLaws d l m J I) ∧
  conullAt d (fun x => allMotions d 0 (positiveWidth M 1) x ∧
    allMotions d 0 (positiveWidth M 3) x ∧ allMotions d (width M 2) (positiveWidth M 3) x)

/-- All-child change of observation for the original least-live
singleton, including the three simultaneous systems. -/
theorem observation_block_comparison (ad : AD M) (e : obstructs p G B) :
    ∃! μ, ∃ h : NativeFair M μ, blockComparison (M:=M) ⟨G,B,μ,p,h,e⟩ := by
  obtain ⟨μ,⟨h,g⟩,_⟩ := observation_flip_comparison ad e
  let D : HistoryData M := ⟨G,B,μ,p,h,e⟩
  exact ⟨μ,⟨h,g.1,fun m => ⟨law_tables D ad (actualBorel_sigma _).2.1 m,
    fun _ r j => history_laws D ad r j m,fun l => ⟨tag_price_tables D ad l m,
      fun z => ⟨generator_laws D ad l z,fun _ _ => roster_laws D ad l z⟩⟩⟩,
      three_systems D ad⟩,fun _ t => native_fair_unique t.choose h⟩

end IU881.Freeze.Block
