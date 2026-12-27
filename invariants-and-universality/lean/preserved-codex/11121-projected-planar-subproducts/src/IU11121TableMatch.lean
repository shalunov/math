import IU11121Subextension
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

theorem components (R : RandomOver V W k) (pr : ProdSet V.toSets a d t)
    (sub : W.sub a₁ (R.old t)) (edge : W.atPair a₁ x₁ y₁) :
    ∃ u v, V.mem u a ∧ V.mem v d ∧ R.old u = x₁ ∧ R.old v = y₁ := by
  obtain ⟨w,m,eq⟩ := (R.membership _ _).mp (sub _ edge)
  obtain ⟨u,v,hu,hv,rfl⟩ := (pr w).mp m
  exact ⟨u,v,hu,hv,ordered_inj (M := W) ((lift_ordered R u v).symm.trans eq)⟩

theorem Matches.edge (h : Matches R R' Y a₁ a₂) (u v : V.obj) :
    W.atPair a₁ (R.old u) (R.old v) ↔ W'.atPair a₂ (R'.old u) (R'.old v) := by
  unfold Sets.atPair
  rw [← lift_ordered R,← lift_ordered R',h.2.2]

theorem Matches.ex_child (sq : ProdSet V.toSets V.omega V.omega Q)
    (mt : Matches R R' Q C₁ C₂) (mv : Matches R R' V.omega v₁ v₂) (n : V.obj)
    (h : ∃ z, W.atPair C₁ (R.old n) z ∧ W.mem z v₁) :
    ∃ z, W'.atPair C₂ (R'.old n) z ∧ W'.mem z v₂ := by
  obtain ⟨z,e,hz⟩ := h
  obtain ⟨_,w,_,_,_,rfl⟩ := components R sq mt.1 e
  exact ⟨_,(mt.edge n w).mp e,(mv.2.2 _).mp hz⟩

theorem Matches.probe (cube : ProdSet V.toSets V.omega Q U)
    (m : Matches R R' U A₁ A₂) (mx : Matches R R' Q x₁ x₂)
    (mv : Matches R R' V.omega v₁ v₂)
    (read : ∀ n q, W.atPair A₁ n q → (W.mem n v₁ ↔ W.mem q x₁)) :
    ∀ n q, W'.atPair A₂ n q → (W'.mem n v₂ ↔ W'.mem q x₂) := by
  intro n q edge
  obtain ⟨u,v,_,_,rfl,rfl⟩ := components R' cube m.2.1 edge
  exact (mv.2.2 u).symm.trans ((read _ _ ((m.edge u v).mpr edge)).trans (mx.2.2 v))

def SameTables {V W W' : ZFCModel.{0}} {k l : V.obj} (R : RandomOver V W k)
    (R' : RandomOver V W' l) (Q U : V.obj) (T A B D J C : W.obj) (T' A' B' D' J' C' : W'.obj) :=
  Matches R R' V.omega T T' ∧ Matches R R' U A A' ∧ Matches R R' U B B' ∧
  Matches R R' U D D' ∧ Matches R R' Q J J' ∧ Matches R R' Q C C'

theorem SameTables.symm (same : SameTables R R' Q U T₁ A₁ B₁ D₁ J₁ C₁ T₂ A₂ B₂ D₂ J₂ C₂) :
    SameTables R' R Q U T₂ A₂ B₂ D₂ J₂ C₂ T₁ A₁ B₁ D₁ J₁ C₁ := by
  obtain ⟨t,a,b,d,j,c⟩ := same
  exact ⟨t.symm,a.symm,b.symm,d.symm,j.symm,c.symm⟩

end
end IU11121.Spectra
