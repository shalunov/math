import IU881TailChoice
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
variable {R₁ : N M → N M → Real M → M.obj}

theorem mass_zero (g : BorelProbability M μ) (e : M.mem E (ActualBorel M)) :
    amount M μ E = 0 ↔ IU823FO.read M μ E = M.empty := by
  refine ⟨fun h => ?_,fun h => by rw [amount,h,cv_zero]⟩
  rw [← cv_raw (show inUnit M (IU823FO.read M μ E) from
    ⟨g.1.2 _ e,probability_cut_bounded g e⟩)]
  unfold amount at h
  rw [h]; rfl

theorem no_mass (g : BorelProbability M μ) (e : M.mem E (ActualBorel M))
    (u : M.mem X (ActualBorel M)) (w : M.sub X E) (t : IU823FO.read M μ E = M.empty) :
    IU823FO.read M μ X = M.empty := by
  have a := probability_mono g u e w
  rw [t] at a
  exact eqSub a (subNil _)

/-- Countable null unions for either of the actual probability graphs,
including a section that need not itself be fair. -/
theorem zero_family {P₁ : N M → Real M → Prop} (g : BorelProbability M μ)
    (h : tapeSequence M P₁) (v : ∀ i, zeroEvent M μ (P₁ i)) :
    zeroEvent M μ (fun x => ∃ i, P₁ i x) := by
  obtain ⟨r,t,b⟩ := tape_roster h (fun i => (v i).1)
  refine ⟨roster_borel h (fun i => (v i).1),?_⟩
  have w := disjointize_borel r
  have u := disjointize_disjoint (G:=tapeRoster M P₁) (fun i => ((actualBorel_spec _).mp (r.2 _ i.ok)).1)
  rw [b,← disjointize_union,g.2.2.2 _ w u]
  apply countableCutSum_empty (probability_values_maps g w)
  intro i
  rw [values_read]
  refine no_mass g (v i).1 (w.2 _ i.ok) ?_ (v i).2
  rw [disjointize_read,← t i]
  exact fun _ f => ((clopenDiff_spec _ _ _).mp f).1

theorem section_tiny (ad : AD M) (p : M.mem E (ActualBorel M)) (u : M.mem X (ActualBorel M))
    (w : IU823FO.read M d.μ (TapeMeet M X (obsPull M d.G d.B E)) = M.empty) (n : N M) :
    zeroEvent M (observedMass d) (fun y => M.mem y.v E ∧ M.sub (mesh n) (kernelSection d X y)) := by
  let P := fun y : Real M => M.mem y.v E ∧ M.sub (mesh n) (kernelSection d X y)
  have r := section_unit d (kernel_at_data d ad) u
  have h : BTest M P := (test_mem p).conj ((fixedRails (mesh_mem n)).sub r.r)
  have z : IU823FO.read M d.μ (TapeMeet M X (obsPull M d.G d.B (tapeSet M P))) = M.empty := by
    refine no_mass d.m.1 (borel_meet u (pull_borel d.e p)) (borel_meet u (pull_borel d.e h.borel)) ?_ w
    intro a e
    rw [tapeMeet_spec,pull_mem] at e ⊢
    exact ⟨e.1,e.2.1,((tapeSet_real h.code _).mp e.2.2).1⟩
  have y : railIntegral (kernelSection d X) (observedMass d) (tapeSet M P) = M.empty :=
    (observation_tested_event d ad h.borel u).1.trans z
  have q := (rail_between r (observed_finite d) h.borel (mesh_mem n) (cutOne_mem M)
    (fun x g => ⟨((tapeSet_real h.code _).mp g).2,r.b x⟩)).1
  rw [y] at q
  have e := eqSub q (subNil _)
  have g := observed_law d
  have a : inUnit M (IU823FO.read M (observedMass d) (tapeSet M P)) :=
    ⟨g.1.2 _ h.borel,probability_cut_bounded g h.borel⟩
  have b := cv_mul (show inUnit M (mesh n) from ⟨mesh_mem _,mesh_unit _⟩) a
  rw [e,cv_zero,value_mesh] at b
  exact ⟨h.borel,(mass_zero g h.borel).mp ((mul_eq_zero.mp b.symm).resolve_left (density_pos n).ne')⟩

theorem meshCode (v : Num A i) : V A (fun x => mesh (i x)) := by
  have r := gridV v (Num.const (S 0))
  simp only [grid_next] at r
  exact r

theorem tiny_below {L : M.obj} (u : inUnit M L) (v : L ≠ M.empty) :
    ∃ i : N M, M.sub (mesh i) L := by
  have r : 0 < cutVal M L := by
    refine lt_of_le_of_ne (cutVal_nonnegative _) (fun e => v ?_)
    rw [← cv_raw u,← e]; rfl
  obtain ⟨n,p⟩ := density_small zero_le_one r
  refine ⟨n,(cv_le ⟨mesh_mem n,mesh_unit _⟩ u).mp ?_⟩
  rw [value_mesh]; rw [_root_.one_mul] at p; exact p.le
end IU881.Freeze.Block.Fourier
