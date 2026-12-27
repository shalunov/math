import IU881CarryLine
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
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

theorem double_unique (u : M.mem X (NumberCuts M)) (v : M.mem Y (NumberCuts M))
    (p : M.sub X (CutOne M)) (q : M.sub Y (CutOne M)) (t : twiceCut M X = twiceCut M Y) :
    X = Y := by
  unfold twiceCut at t
  rcases cut_comparable u v with s|s
  · exact eqSub s (bounded_cut_cancel _ _ _ v u u q p p (by
      rw [t]; exact cut_add_mono v u v v (subId _) s))
  exact eqSub (bounded_cut_cancel _ _ _ u v v p q q (by
    rw [← t]; exact cut_add_mono u v u u (subId _) s)) s

theorem carry_mass (m : NativeFair M μ) (a k : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) :
    read M μ (carryCell a w b k) = mesh k := by
  apply D.ind (r:=fun i => read M μ (carryCell a w b i) = mesh i) _ _ _ k
  · have i := Num.norm (V.root M)
    have c : V (base M) (fun z => carryCell a w b (asN M z)) :=
      vcut (V.const _) (carries_code a w b i.up (RV.view (V.last _)))
    have r := vRationalCutRead (dyV i (Num.const 0))
    simp only [qRead_code] at r
    exact ((V.const μ).rd c).eq r
  · have y : carryCell a w b 0 = IU882.C M := by
      apply event_congr (carries_test a w b 0).code (actualBorel_sigma M).2.1
      exact fun x => iff_of_true (fun i v => (lt0 i v).elim) ((M.power_spec _ _).mpr x.sub)
    have r := grid_top (M:=M) 0
    rw [pow,stretch_zero] at r
    rw [y,m.1.2.2.1,← r]
    exact grid_next 0 0
  intro i h
  have v : M.mem (carryCell a w b (S i)) (ActualBorel M) := (carries_test _ _ _ _).borel
  have q := grid_le_one (S i) (Sle.mpr (pow_pos (S i)))
  rw [grid_next] at q
  apply double_unique (m.1.1.2 _ v) (mesh_mem _) ((fair_law m).2.2.1 _ v) q
  rw [← carry_split m a i s t,h,twiceCut,mesh_half]

def endlessCarry (a w b : N M) (x : Real M) :=
  ∀ k, carries a w b k x

theorem endless_test (a w b : N M) : BTest M (endlessCarry a w b) :=
  test_all (carries_code a w b) (carries_test a w b)

theorem endless_zero (m : NativeFair M μ) (a : N M) (s : 0 < w) (t : b = 0 ∨ b = 1) :
    zeroEvent M μ (endlessCarry a w b) := by
  have c := endless_test a w b
  refine ⟨c.borel,eqSub ?_ (subNil _)⟩
  intro z h
  let q := qRead M z
  have e := qCode_read (((numerical_cut_spec _).mp (m.1.1.2 _ c.borel)).1 _ h)
  have g : M.sub (tapeSet M (endlessCarry a w b)) (carryCell a w b q.den) := by
    intro y v
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp c.borel).1 _ v)
    exact (carry_mem _ _ _ _ x).mpr (((tapeSet_real c.code _).mp v) _)
  have l := probability_mono m.1 c.borel
    (show M.mem (carryCell a w b q.den) (ActualBorel M) from (carries_test _ _ _ _).borel) g _ h
  rw [carry_mass m a _ s t,← e] at l
  exact (qLt_irrefl q (qLt_trans ((rationalCut_has _ _).mp l) (mesh_small q))).elim

end IU881.Freeze
