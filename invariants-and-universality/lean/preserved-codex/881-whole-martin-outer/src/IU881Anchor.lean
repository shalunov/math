import IU881CloudCore
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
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
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}

theorem summability_test (g : Process M Z₁) :
    BTest M (fun x => CutSummable M (fun i => Z₁ i x)) := by
  have t : tapeSequence M (boundedPath Z₁) := by
    intro Γ A i y v w
    apply D.allN
    exact (g.valueV (Num.norm (V.last _)) w.up).le (ordV v.up)
  apply (test_ex t (path_test g)).of_iff
  intro x; rw [g.summable]
  constructor
  · rintro ⟨k,t⟩; exact ⟨_,t⟩
  rintro ⟨c,y⟩
  obtain ⟨i,r⟩ := bounded_ordinal c (by have h := y 0; rw [fold_zero (g.seq x).1] at h; exact h)
  exact ⟨i,fun n => (y n).trans r⟩

theorem summability_metric (f : Process M Z₁) (g : Process M Z₂) (x : Real M) :
    CutSummable M (fun i => squareChange M (Z₁ i x) (Z₂ i x)) ↔
      comparableRows (sequenceAt Z₁ x) (sequenceAt Z₂ x) := by
  change CutSummable M (fun i => changeSeq Z₁ Z₂ i x) ↔ _
  rw [Process.summable (Z₁:=changeSeq Z₁ Z₂) (f.changed g)]
  simp only [comparableRows,metric_fold f g]

theorem compare_test (g : Process M Z₁) (h : boundedSeq J) :
    BTest M (fun x => comparableRows (sequenceAt Z₁ x) J) := by
  apply (summability_test (g.changed (Process.fixed h))).of_iff
  intro x
  have e : sequenceAt (fun i => constantRail M (J i)) x = J := funext fun i => constant_value (h.2 i).1 x
  exact (summability_metric g (Process.fixed h) x).trans (by rw [e])

theorem core_cloud (ad : AD M) (h : systemGap d β m) (p : conullAt d (edgesFinite d β m))
    (z : 0 < width M m) (g : star (width M m) v) (r : 0 < ε) (l : ε+ε < 1) :
    ∃ δ, 0 < δ ∧ narrow δ ∧ ∀ u, star (width M m) u →
      uniformCover M d.μ ε (coreAt d β m v δ u) := by
  have a : 0 < radius M := density_pos _
  obtain ⟨δ,t,b,y⟩ := vector_collapse d ad h p z g (mul_pos a r)
  exact ⟨δ,t,b,fun _ o => common_lengths d ad ⟨b,y⟩ l o⟩

theorem radius_small (M : Model.{u}) : radius M + radius M < 1 := by
  have := radius_exact M
  have : (0 : SR M) < 1 := zero_lt_one
  grind only

theorem common_anchor (ad : AD M) (h : systemGap d β m) (p : conullAt d (edgesFinite d β m))
    (z : 0 < width M m) (g : star (width M m) v) :
    ∃ x : Real M, ∀ u, star (width M m) u → conullAt d (fun y =>
      comparableRows (sequenceAt (traceRow d β m u) y) (sequenceAt (traceRow d β m v) x)) := by
  have r : 0 < radius M := density_pos _
  have l := radius_small M
  obtain ⟨δ,t,b,y⟩ := core_cloud d ad h p z g r l
  obtain ⟨E,e,q,f⟩ := y v g
  obtain ⟨x,w⟩ := BorelEvent d.m e (by grind only)
  have a := trace_ok d ad β m v
  refine ⟨x,fun u j => ?_⟩
  have o := trace_ok d ad β m u
  let T (s : Real M) :=
    comparableRows (sequenceAt (traceRow d β m u) s) (sequenceAt (traceRow d β m v) x)
  have s : BTest M T := compare_test o (a.seq x)
  have full : amount M d.μ (tapeSet M T) = 1 := by
    apply le_antisymm (amount_unit d.m s.borel).2
    apply scale_vanish r.le
    intro n
    have c := density_pos n
    have y₁ : density n ≤ 1 := (from_order c.le zero_le_one).mp (mesh_unit n)
    have y₂ : radius M * density n ≤ radius M := (mul_le_mul_of_nonneg_left y₁ r.le).trans
      (by rw [_root_.mul_one])
    obtain ⟨η,t',b',y'⟩ := core_cloud d ad h p z g (mul_pos r c) (by grind only)
    obtain ⟨F₁,f₁,q₁,y₃⟩ := y' v g
    obtain ⟨F₂,f₂,q₂,y₄⟩ := y' u j
    obtain ⟨s',i₁,i₂⟩ := meet_large d.m e f₁ (by grind only)
    have j₁ := core_pair d ad b t (f x w) (f s' i₁)
    have u₁ : M.sub F₂ (tapeSet M T) := by
      intro w u₁
      obtain ⟨y₅,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp f₂).1 _ u₁)
      exact (tapeSet_real s.code _).mpr (comparable_join (o.seq y₅).1 (a.seq x).1 (a.seq s').1
        (core_pair d ad b' t' (y₄ y₅ u₁) (y₃ s' i₂)) j₁)
    have := amount_order d.m f₂ s.borel u₁
    grind only
  exact ⟨_,(amount_full d.m s.borel).mpr full,fun _ i => (tapeSet_real s.code _).mp i⟩

theorem conull_tags {P : N M → Real M → Prop} (s : Set (N M)) (b : s.Finite)
    (w : ∀ i ∈ s, conullAt d (P i)) : conullAt d (fun x => ∀ i ∈ s, P i x) := by
  induction s,b using Set.Finite.induction_on with
  | empty => exact conullOf d (fun _ _ u => u.elim)
  | @insert a s _ _ ih =>
    obtain ⟨E,e,t⟩ := conullAnd d (w _ (.inl rfl)) (ih (fun i j => w i (.inr j)))
    refine ⟨E,e,?_⟩
    rintro x u i (rfl|g)
    · exact (t x u).1
    exact (t x u).2 i g
end IU881.Freeze.Block.Fourier
