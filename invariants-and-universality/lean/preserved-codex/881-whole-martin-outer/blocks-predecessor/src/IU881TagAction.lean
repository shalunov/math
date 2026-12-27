import IU881TagMeasure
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

theorem no_series (M : Model.{u}) : CutSummable M (fun _ => M.empty) := by
  have w : wordTable M (NumberCuts M) (fun _ => M.empty) :=
    word_table (V.const _) (fun _ => numerical_zero _)
  have a := accSum w.1 w.2
  refine ⟨w,qOne M,fun x u => ?_⟩
  obtain ⟨k,t⟩ := (countableCutSum_has _ _).mp u
  have e : SumTo M (wordGraph M (fun _ => M.empty)) k = M.empty := by
    apply D.ind (r:=fun i => SumTo M (wordGraph M (fun _ => M.empty)) i = M.empty)
      (a.code.eq (V.const _)) a.start _ k
    intro i h
    rw [a.step,h,cut_add_zero (numerical_zero M)]
  rw [e] at t
  exact (M.empty_spec _ t).elim

theorem tree_series {J : N M → N M → M.obj} (v : ∀ c, belowWord m a c → CutSummable M (J c)) :
    CutSummable M (fun i => treeSum m a (fun c => J c i)) := by
  induction m generalizing a with
  | zero => exact v a rfl
  | succ _ ih =>
    exact (ih (a:=extend a 0) (fun c h => v c (.inl h))).add
      (ih (a:=extend a 1) (fun c h => v c (.inr h)))

theorem star_series {J : N M → N M → M.obj} (v : ∀ c, star (width M m) c → CutSummable M (J c)) :
    CutSummable M (fun i => starSum m (fun c => J c i)) := by
  let F := fun (c i : N M) => if star (width M m) c then J c i else M.empty
  apply tree_series (J:=F)
  intro c _
  by_cases h : star (width M m) c
  · simpa only [F,h,ite_true] using v c h
  simp only [F,h,ite_false]
  exact no_series M

theorem star_congr {J H : N M → M.obj} (h : ∀ v, star (width M m) v → J v = H v) :
    starSum m J = starSum m H := by
  apply tree_congr
  intro i _
  by_cases t : star (width M m) i
  · rw [ite_eq_left t,ite_eq_left t,h i t]
  rw [ite_eq_right t,ite_eq_right t]

variable (T₁ : Motion l m) (L₁ : N M → N M)

/-- Counting measure on nonzero tags times the unaltered raw law.
The common finite normalizing factor cancels from invariance. -/
def tagMass (m : Nat) (E : N M → M.obj) :=
  starSum m (fun v => read M d.μ (E v))

def motionLoss (x : Real M) (k : N M) :=
  starSum m (fun v => tagLoss d T₁ v (L₁ v) x k)

def actsOnTags :=
  (∀ v, star (width M m) v → star (width M m) (L₁ v) ∧ transports T₁ v (L₁ v)) ∧
  ∀ J, (∀ v, star (width M m) v → M.mem (J v) (NumberCuts M)) →
    starSum m (fun v => J (L₁ v)) = starSum m J

theorem tagged_measure (e : actsOnTags T₁ L₁) {E : N M → M.obj}
    (c : ∀ v, star (width M m) v → M.mem (E v) (ActualBorel M)) :
    tagMass d m (fun v => T₁.pull (E (L₁ v))) = tagMass d m E := by
  exact (star_congr (m:=m) (J:=fun v => read M d.μ (T₁.pull (E (L₁ v))))
    (H:=fun v => read M d.μ (E (L₁ v)))
    (fun v h => (T₁.law d.m (c _ (e.1 v h).1)).2)).trans
      (e.2 (fun v => read M d.μ (E v)) (fun _ h => d.m.1.1.2 _ (c _ h)))

theorem motion_loss_series (e : actsOnTags T₁ L₁) (x : Real M) (g : goodMotion d T₁ x) :
    CutSummable M (motionLoss d T₁ L₁ x) :=
  star_series (J:=fun v => tagLoss d T₁ v (L₁ v) x) (fun v h => g.2.2 _ _ (e.1 v h).2)

variable {r s t : N M}

theorem shear_acts (l : N M) (p : r < width M m) (q : s < width M m) (e : r ≠ s)
    (h : t = 0 ∨ t = 1) :
    actsOnTags (signedShear (offsets l p q e) h) (tagMap (width M m) r s) :=
  ⟨fun _ y => ⟨tag_star p q e y,transport_shear l p q e h y⟩,fun _ y => star_invariant p q e y⟩

theorem translation_acts (l : N M) (p : r < width M m) (e : 0 < width M m)
    (h : t = 0 ∨ t = 1) : actsOnTags (translation l (plus l r) e h) id :=
  ⟨fun _ y => ⟨y,transport_translation l p e h y⟩,fun _ _ => rfl⟩

theorem prefix_acts (p : n < l) (e : 0 < width M m) : actsOnTags (prefixFlip l n e) id :=
  ⟨fun _ y => ⟨y,transport_prefix p e y⟩,fun _ _ => rfl⟩

end IU881.Freeze.Block
