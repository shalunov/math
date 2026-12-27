import IU11121RowsFiniteCost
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

variable {A' B' μ' S' E' : W.obj}

def Chart (V : ZFCModel.{0}) (F f u S A : V.obj) (X Y : V.obj → V.obj) :=
  ∀ j, V.mem j V.omega → ∀ z, V.mem z (V.app A j) ↔
    V.mem z S ∧ Window V F f u j (X z) (Y z)

def Compatible (V : ZFCModel.{0}) (d s t : V.obj) :=
  ∀ i, V.mem i d → (V.mem i s ↔ V.mem i t)

theorem same_probe (mf : V.Map f V.omega Q) (md : V.mem d V.omega)
    (de : V.sub d e) (ps : Probe V f d s x) (pt : Probe V f e t x) : Compatible V d s t := by
  intro i mi
  have edge := (mf.2 i (V.omega_ord.1 _ md _ mi)).2
  exact (ps _ _ mi edge).trans (pt _ _ (de _ mi) edge).symm

theorem same_lift {x : W.obj} (mf : V.Map f V.omega Q)
    (md : V.mem d V.omega) (me : V.mem e V.omega) (de : V.sub d e)
    (ps : Probe W (R.old f) (R.old d) (R.old s) x)
    (pt : Probe W (R.old f) (R.old e) (R.old t) x) : Compatible V d s t :=
  fun _ mj => ((probe_lift R mf md).mp ps _ mj).trans
      ((probe_lift R mf me).mp pt _ (de _ mj)).symm

theorem restrict_probe (de : V.sub d e) (c : Compatible V d s t)
    (pt : Probe V f e t x) : Probe V f d s x :=
  fun _ _ m h => (c _ m).trans (pt _ _ (de _ m) h)

theorem window_alternative {X Y : V.obj → V.obj} {X' Y' : W.obj → W.obj}
    (book : Catalog V Q L J D f F) (ch : Chart V F f u S A X Y)
    (ch' : Chart W (R.old F) (R.old f) (R.old u) S' A' X' Y')
    (mi : V.mem i V.omega) (mj : V.mem j V.omega)
    (md : V.mem d V.omega) (me : V.mem e V.omega)
    (ri : V.app F i = V.ordered d (V.ordered s t))
    (rj : V.app F j = V.ordered e (V.ordered a b)) (de : V.sub d e) :
    V.sub (V.app A j) (V.app A i) ∨
      (Disjoint V.toSets (V.app A i) (V.app A j) ∧
       Disjoint W.toSets (W.app A' (R.old i)) (W.app A' (R.old j))) := by
  obtain ⟨_,_,_,mf,_,mF,_⟩ := book
  by_cases same : (u = V.empty → Compatible V d s a) ∧ Compatible V d t b
  · left
    intro z m
    obtain ⟨mz,w⟩ := (ch _ mj _).mp m
    obtain ⟨x,y⟩ := (window_iff mF rj mj).mp w
    exact (ch _ mi _).mpr ⟨mz,(window_iff mF ri mi).mpr
      ⟨fun h => restrict_probe de (same.1 h) (x h),restrict_probe de same.2 y⟩⟩
  right
  constructor
  · intro z h g
    obtain ⟨x,y⟩ := (window_iff mF ri mi).mp ((ch _ mi _).mp h).2
    obtain ⟨x',y'⟩ := (window_iff mF rj mj).mp ((ch _ mj _).mp g).2
    exact same ⟨fun e => same_probe mf md de (x e) (x' e),same_probe mf md de y y'⟩
  intro z h g
  obtain ⟨x,y⟩ := (window_lift R mF ri mi).mp ((ch' _ ((old_nat R _).mpr mi) _).mp h).2
  obtain ⟨x',y'⟩ := (window_lift R mF rj mj).mp ((ch' _ ((old_nat R _).mpr mj) _).mp g).2
  exact same ⟨fun e => same_lift mf md me de (x e) (x' e),same_lift mf md me de y y'⟩

theorem window_separated {X Y : V.obj → V.obj} {X' Y' : W.obj → W.obj}
    (book : Catalog V Q L J D f F) (ch : Chart V F f u S A X Y)
    (ch' : Chart W (R.old F) (R.old f) (R.old u) S' A' X' Y') :
    Separated R A A' := by
  intro i j mi mj
  obtain ⟨d,s,t,md,ri⟩ := catalog_row book mi
  obtain ⟨e,a,b,me,rj⟩ := catalog_row book mj
  by_cases de : V.sub d e
  · exact .inr (window_alternative book ch ch' mi mj md me ri rj de)
  have ed : V.sub e d := by
    rcases V.omega_ord.2.2 _ _ md me with rfl|l|l
    · exact fun _ m => m
    · exact (de (V.omega_ord.2.1 _ me _ l)).elim
    exact V.omega_ord.2.1 _ md _ l
  rcases window_alternative book ch ch' mj mi me md rj ri ed with sub|⟨h,g⟩
  · exact .inl sub
  exact .inr (.inr ⟨fun z a b => h z b a,fun z a b => g z b a⟩)

end
end IU11121.Spectra.FreshRows
