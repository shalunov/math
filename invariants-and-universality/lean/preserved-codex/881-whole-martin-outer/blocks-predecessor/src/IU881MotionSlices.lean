import IU881MotionJoint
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

variable (T₁ : Motion l m) {S₁ S₂ : Real M → Prop}

def slice (a j r : N M) (P Q : Real M → Prop) :=
  markedTest d (marked M a (bank d T₁ j)) (tapeSet M (pairTest j r P Q))

theorem slice_typed (a j r : N M) (p : BTest M S₁) (q : BTest M S₂) :
    M.mem (slice d T₁ a j r S₁ S₂) (ActualBorel M) :=
  markedTest_borel d (marked_borel a (entry (bank_labels d T₁).1 j)) (paired_name_test j r p q).borel

theorem slice_names (a j r : N M) (p : BTest M S₁) (q : BTest M S₂) (x : Real M) :
    M.mem x.v (slice d T₁ a j r S₁ S₂) ↔
    (InCyl x a ∧ label d T₁ x = j) ∧ pairTest j r S₁ S₂ (observes d x) := by
  rw [slice,markedTest,marked,tapeMeet_spec,tapeMeet_spec,inputCell_spec,(bank_labels d T₁).2,pull_mem,
    view_eq,and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub),
    and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub),
    tapeSet_real (paired_name_test j r p q).code]
  rfl

theorem slice_joint (a j r : N M) (p : BTest M S₁) (q : BTest M S₂)
    (x : Real M) (u : M.mem x.v (joint d T₁)) :
    M.mem x.v (slice d T₁ a j r S₁ S₂) ↔ InCyl x a ∧ label d T₁ x = j ∧
      label d T₁.inv (T₁.go x) = r ∧ S₁ (observes d x) ∧ S₂ (observes d (T₁.go x)) := by
  rw [slice_names d T₁ a j r p q x,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  rintro rfl
  rw [pairTest,joint_reverse d T₁ r x u,joint_read d T₁ x u]
  tauto

def matched (a b : N M) := ∀ x, InCyl x a ↔ InCyl (T₁.go x) b

theorem slice_mass (e : fullEvent M d.μ (joint d T₁)) (j r : N M)
    (p : BTest M S₁) (q : BTest M S₂) (h : matched T₁ a b) :
    read M d.μ (slice d T₁ a j r S₁ S₂) = read M d.μ (slice d T₁.inv b r j S₂ S₁) := by
  have g := slice_typed d T₁ a j r p q
  have v := T₁.law d.m (slice_typed d T₁.inv b r j q p)
  rw [← v.2,conull_meet d.m g e.1 e.2,conull_meet d.m v.1 e.1 e.2]
  apply congrArg (read M d.μ)
  apply M.ext
  intro z
  rw [tapeMeet_spec,tapeMeet_spec]
  by_cases u : M.mem z (joint d T₁)
  · obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp e.1).1 _ u)
    rw [T₁.mem,slice_joint d T₁ a j r p q _ u,
      slice_joint d T₁.inv b r j q p _ ((joint_inv d T₁ x).mpr u),h]
    have f : T₁.inv.go (T₁.go x) = x := T₁.undo x
    have t : T₁.inv.inv = T₁ := rfl
    rw [f,t]
    tauto
  simp [u]

def estimate (j a c : N M) := law d (bank d T₁ j) m a c

theorem sliced_bounds (ad : AD M) (j r : N M) (h : Level k a) (u : belowWord m a c)
    (p : BTest M S₁) (q : BTest M S₂) (v : M.mem L (NumberCuts M)) (w : M.mem R (NumberCuts M))
    (y : ∀ z, S₁ z → M.sub L (estimate d T₁ j a c z) ∧ M.sub (estimate d T₁ j a c z) R) :
    M.sub (CutMul M L (read M d.μ (slice d T₁ a j r S₁ S₂)))
      (read M d.μ (slice d T₁ c j r S₁ S₂)) ∧
    M.sub (read M d.μ (slice d T₁ c j r S₁ S₂))
      (CutMul M R (read M d.μ (slice d T₁ a j r S₁ S₂))) := by
  have e := entry (bank_labels d T₁).1 j
  have g := rail_between ((law_unit d ad e h u).tape d) (fair_law d.m)
    (slice_typed d T₁ a j r p q) v w (fun x z => y _ ((slice_names d T₁ a j r p q x).mp z).2.1)
  unfold slice at *
  rw [law_test d ad e h u (paired_name_test j r p q).borel] at g
  exact g

theorem slice_null (ad : AD M) (e : fullEvent M d.μ (joint d T₁)) (j r : N M)
    {c' : N M} (h : Level k a) (h' : Level k b) (u : belowWord m a c) (u' : belowWord m b c')
    (i : matched T₁ a b) (y : matched T₁ c c') {q s : QPos M} (v : QLt q s) (w : cutHas (CutOne M) s) :
    read M d.μ (slice d T₁ a j r (fun z => ¬ cutHas (estimate d T₁ j a c z) q)
      (fun z => cutHas (estimate d T₁.inv r b c' z) s)) = M.empty := by
  have g : UnitRail M (estimate d T₁ j a c) := law_unit d ad (entry (bank_labels d T₁).1 j) h u
  have f : UnitRail M (estimate d T₁.inv r b c') := law_unit d ad (entry (bank_labels d T₁.inv).1 r) h' u'
  have p := (g.r.has q).neg
  have t := f.r.has s
  have a₁ := (sliced_bounds d T₁ ad j r h u p t (numerical_zero M) (rationalCut_mem q)
    (fun z z' => ⟨subNil _,rational_not_mem (g.r.cut z) z'⟩)).2
  have a₂ := (sliced_bounds d T₁.inv ad r j h' u' t p (rationalCut_mem s) (cutOne_mem M)
    (fun z z' => ⟨rational_cut_below_positive (f.r.cut z) z',f.b z⟩)).1
  rw [← slice_mass d T₁ e j r p t i,← slice_mass d T₁ e j r p t y] at a₂
  have b₁ := slice_typed d T₁ a j r p t
  have b₂ := d.m.1.1.2 _ b₁
  have b₃ := subChain a₂ a₁
  rw [cutMul_comm (rationalCut_mem s) b₂,cutMul_comm (rationalCut_mem q) b₂] at b₃
  apply Classical.byContradiction
  intro ne
  have o := mass_cancel b₂ ne ((fair_law d.m).2.2.1 _ b₁) (rationalCut_mem s) (rationalCut_mem q)
    (subChain (rat_mono v) (rational_cut_below_positive (cutOne_mem M) w)) b₃
  exact qLt_irrefl q ((rationalCut_has _ _).mp (o _ ((rationalCut_has _ _).mpr v)))

end IU881.Freeze.Block
