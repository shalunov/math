import IU11121TableMatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ T₁ A₁ B₁ D₁ J₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ T₂ A₂ B₂ D₂ J₂ C₂ x₂ y₂ v₂ : W'.obj}

variable (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (same : SameTables R R' Q U T₁ A₁ B₁ D₁ J₁ C₁ T₂ A₂ B₂ D₂ J₂ C₂)
    (mx : Matches R R' Q x₁ x₂) (my : Matches R R' Q y₁ y₂)
include sq cube same mx my

theorem SameTables.transfer (mv : Matches R R' V.omega v₁ v₂)
    (h : Accepts W (R.old Q) T₁ A₁ B₁ D₁ J₁ C₁ x₁ y₁ v₁) :
    Accepts W' (R'.old Q) T₂ A₂ B₂ D₂ J₂ C₂ x₂ y₂ v₂ := by
  obtain ⟨t,a,b,d,j,c⟩ := same
  obtain ⟨full,left,right,diff,joins,_⟩ := h
  refine ⟨?_,a.probe cube mx mv left,b.probe cube my mv right,?_,?_,?_⟩
  · intro n m
    obtain ⟨z,_,rfl⟩ := (R'.membership _ _).mp (t.2.1 n m)
    exact (mv.2.2 z).mp (full _ ((t.2.2 z).mpr m))
  · intro n m l e
    obtain ⟨u,v,_,hv,rfl,eq⟩ := components R' cube d.2.1 e
    obtain ⟨w,z,_,_,rfl⟩ := (sq _).mp hv
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := W') ((lift_ordered R' w z).symm.trans eq)
    rw [← lift_ordered R'] at e
    have e' := (d.edge _ _).mpr e
    rw [lift_ordered R] at e'
    rw [← mv.2.2,← mv.2.2,← mv.2.2,diff _ _ _ e']
  · intro n m e
    obtain ⟨u,v,_,_,rfl,rfl⟩ := components R' sq j.2.1 e
    exact (mv.2.2 u).symm.trans ((joins _ _ ((j.edge _ _).mpr e)).trans
      ⟨c.ex_child sq mv v,c.symm.ex_child sq mv.symm v⟩)
  intro n q e
  have m := e.elim (fun h => a.2.1 _ h) (fun h => b.2.1 _ h)
  obtain ⟨u,v,_,hv,eq⟩ := (lift_set_product R' cube _).mp m
  exact (ordered_inj (M := W') eq).2.symm ▸ hv

theorem accepted_iff (mv : Matches R R' V.omega v₁ v₂) :
    Accepts W (R.old Q) T₁ A₁ B₁ D₁ J₁ C₁ x₁ y₁ v₁ ↔
    Accepts W' (R'.old Q) T₂ A₂ B₂ D₂ J₂ C₂ x₂ y₂ v₂ :=
  ⟨same.transfer sq cube mx my mv,same.symm.transfer sq cube mx.symm my.symm mv.symm⟩

/-- Any assignment found in the projected extension can be evaluated in
the full model. Existence of such an assignment is not implicit here. -/
theorem reflect_value (sp : Subproduct R R' p) (cs : CodeSupport R')
    {i₁ : W.obj} (code : PlaneCode W i₁ a₁ (R.old Q) (R.old U) (R.old n) T₁ A₁ B₁ D₁ J₁ C₁)
    (hx : W.mem x₁ i₁) (hy : W.mem y₁ i₁) (sv : W'.sub v₂ W'.omega)
    (ok : Accepts W' (R'.old Q) T₂ A₂ B₂ D₂ J₂ C₂ x₂ y₂ v₂) :
    W'.mem (R'.old n) v₂ ↔ W.atPair a₁ x₁ y₁ := by
  rw [← lift_omega R'] at sv
  obtain ⟨v₁,mv⟩ := sp.raise cs (V.refl_bound _) ⟨_,V.laws.infinity.1.1⟩ sv
  have sub := mv.1
  rw [lift_omega R] at sub
  exact (mv.2.2 n).symm.trans ((code.2.2.2.2.2.2.2 x₁ y₁ hx hy).2 v₁ sub
    ((accepted_iff sq cube same mx my mv).mpr ok))

end
end IU11121.Spectra
