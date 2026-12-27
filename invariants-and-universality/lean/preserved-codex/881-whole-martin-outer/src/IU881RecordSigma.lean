import IU881Resolved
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
variable {J₀ : Real M → Real M}
def tapeMaps (M : Model.{u}) (J₀ : Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {v : Γ → Real M}, RV A v → RV A (fun t => J₀ (v t))

theorem byRecordSetV (w : tapeMaps M J₀) (g : V A f) :
    D A (fun t => byRecord d (fun x => M.mem (J₀ x).v (f t))) := by
  apply D.allN; apply D.ex
  apply D.and (tinyV d.μ (V.last _) (Num.norm (V.last A)).up)
  apply D.exN; apply D.allR; apply D.allR
  have x := (RV.view (V.last A.up.up.up)).up
  have y := RV.view (V.last A.up.up.up.up)
  have n := (Num.norm (V.last A.up.up)).up.up
  have b := (V.last A.up).up.up.up
  have v := g.up.up.up.up.up
  exact (x.v.mem b).neg.imp ((y.v.mem b).neg.imp ((sameRecordV d n x y).imp
    (((w x).v.mem v).iff ((w y).v.mem v))))

theorem byRecord_sigma (w : tapeMaps M J₀)
    (u : ∀ E, M.mem E (ActualBorel M) → BTest M (fun x => M.mem (J₀ x).v E))
    (h : ∀ n y, byRecord d (fun x => M.mem (J₀ x).v (TapeCylinder M n y)))
    (a : M.mem E (ActualBorel M)) :
    byRecord d (fun x => M.mem (J₀ x).v E) := by
  have c (x : Real M) : M.mem (J₀ x).v (IU882.C M) := (M.power_spec _ _).mpr (Real.sub _)
  obtain ⟨D,g⟩ := sep (ActualBorel M) (byRecordSetV d w (V.root M))
  have p : ModelSigma M D := by
    refine ⟨fun _ b => (actualBorel_sigma M).1 _ ((g _).mp b).1,
      (g _).mpr ⟨(actualBorel_sigma M).2.1,trivial_test d (n:=0)
        (fun x z _ => iff_of_true (c x) (c z))⟩,?_,?_⟩
    · intro Y e
      obtain ⟨r,t⟩ := (g _).mp e
      refine (g _).mpr ⟨(actualBorel_sigma M).2.2.1 _ r,t.neg.congr ?_⟩
      intro x _
      rw [clopenDiff_spec,and_iff_right (c x)]
    intro F f
    have v : IU882.Maps M M.omega (ActualBorel M) F :=
      ⟨f.1,fun i y => ((g _).mp (f.2 i y)).1⟩
    have t : tapeSequence M (fun i x => M.mem (J₀ x).v (IU823FO.read M F i.v)) :=
      fun j y => (w y).v.mem ((V.const F).rd j.v)
    refine (g _).mpr ⟨(actualBorel_sigma M).2.2.2 _ v,(byRecord_ex d t
      (fun i => u _ (v.2 _ i.ok)) (fun i => ((g _).mp (f.2 _ i.ok)).2)).congr ?_⟩
    intro x _
    rw [rosterUnion_spec,and_iff_right (c x)]
  exact ((g _).mp ((actualBorel_cyl_iff _).mp a D p (fun n x =>
    (g _).mpr ⟨native_borel_cylinder n x,h n x⟩))).2

theorem byRecord_obs {P₁ : Real M → Prop} (t : BTest M P₁) :
    byRecord d (fun x => P₁ (observes d x)) := by
  have v : tapeMaps M (observes d) := fun w => observationV _ _ w
  refine (byRecord_sigma d v (fun _ h => obs_test d (test_mem h)) ?_ t.borel).congr
    (fun _ _ => tapeSet_real t.code _)
  intro n y
  apply trivial_test d (n:=n)
  intro x z p
  rw [tapeCylinder_spec,tapeCylinder_spec,view_eq,view_eq]
  have f := agreeCyl ((canonical_word (n:=n) ⟨observes d x,rfl⟩ (observes d z)).mpr p.2.2.2)
  exact and_congr (iff_of_true ((M.power_spec _ _).mpr (Real.sub _)) ((M.power_spec _ _).mpr (Real.sub _)))
    ⟨fun h i r => (h i r).trans (f i r),fun h i r => (h i r).trans (f i r).symm⟩
end IU881.Freeze.Block.Fourier
