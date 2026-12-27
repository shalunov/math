import IU11121RowsUniform
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def Catalog (V : ZFCModel.{0}) (Q L J D f F : V.obj) :=
  Lists V L ∧ ProdSet V.toSets L L J ∧ ProdSet V.toSets V.omega J D ∧
  V.Map f V.omega Q ∧ V.Onto f V.omega Q ∧ V.Map F V.omega D ∧ V.Onto F V.omega D

theorem catalog (sq : ProdSet V.toSets V.omega V.omega Q) :
    ∃ L J D f F, Catalog V Q L J D f F := by
  obtain ⟨L,list,sm⟩ := lists V
  obtain ⟨J,hJ⟩ := V.cartesian L L
  obtain ⟨D,hD⟩ := V.cartesian V.omega J
  have qm := V.omega_square sq
  have jm := ZFCModel.trans (M := V) (product_bound hJ sq sm sm) qm
  have dm := ZFCModel.trans (M := V) (product_bound hD sq (V.refl_bound _) jm) qm
  have zero := V.laws.infinity.1.1
  obtain ⟨f,mf,of'⟩ := V.onto_of_small qm ⟨_,(prod_mem sq).mpr ⟨zero,zero⟩⟩
  obtain ⟨F,mF,oF⟩ := V.onto_of_small dm
    ⟨_,(prod_mem (V := V) hD).mpr ⟨zero,(prod_mem (V := V) hJ).mpr ⟨list.empty,list.empty⟩⟩⟩
  exact ⟨L,J,D,f,F,list,hJ,hD,mf,of',mF,oF⟩

def Window (V : ZFCModel.{0}) (F f u j x y : V.obj) :=
  ∃ d s t, V.atPair F j (V.ordered d (V.ordered s t)) ∧
    (u = V.empty → Probe V f d s x) ∧ Probe V f d t y

theorem window_iff (mF : V.Map F V.omega D)
    (row : V.app F j = V.ordered d (V.ordered s t)) (mj : V.mem j V.omega) :
    Window V F f u j x y ↔ (u = V.empty → Probe V f d s x) ∧ Probe V f d t y := by
  constructor
  · rintro ⟨a,b,c,e,g⟩
    obtain ⟨rfl,eq⟩ := ordered_inj (M := V) (row.symm.trans (map_at mF e))
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact g
  exact fun m => ⟨d,s,t,row ▸ (mF.2 _ mj).2,m⟩

def Excluded (V : ZFCModel.{0}) (F f u G H : V.obj) :=
  ∀ j, V.mem j H ↔ V.mem j V.omega ∧ ∀ x y, V.atPair G x y → ¬ Window V F f u j x y

theorem mark (V : ZFCModel.{0}) (F f u G : V.obj) : ∃ H, Excluded V F f u G H := by
  obtain ⟨H,hH⟩ := V.cut V.omega (push F (push f (push u (push G (V.env V.empty)))))
    (fun z => ∀ x y, V.atPair (z 4) x y → ¬ ∃ d s t,
      V.atPair (z 1) (z 0) (V.ordered d (V.ordered s t)) ∧
      ((z 3) = (z 5) → Probe V (z 2) d s x) ∧ Probe V (z 2) d t y)
    (by unfold Probe; repeat' first | apply D.neg | apply D.imp | apply D.both | apply D.every | apply D.some | apply D.iff | apply D.atom | apply D.equal | apply D.atPair | apply liftatPair | apply tOrdered | apply tIndex)
  exact ⟨H,hH⟩

theorem window_lift (R : RandomOver V W k) (mF : V.Map F V.omega D)
    (row : V.app F j = V.ordered d (V.ordered s t)) (mj : V.mem j V.omega) :
    Window W (R.old F) (R.old f) (R.old u) (R.old j) x₁ y₁ ↔
      (u = V.empty → Probe W (R.old f) (R.old d) (R.old s) x₁) ∧
      Probe W (R.old f) (R.old d) (R.old t) y₁ := by
  obtain ⟨map,vals⟩ := lift_map R mF
  rw [lift_omega] at map
  have eq := (vals _ mj).trans (congrArg R.old row)
  rw [lift_ordered,lift_ordered] at eq
  have em : R.old u = W.empty ↔ u = V.empty := by
    rw [← lift_empty R]
    exact ⟨R.inj _ _,congrArg _⟩
  rw [window_iff map eq ((old_nat R _).mpr mj),em]

end
end IU11121.Spectra.FreshRows
