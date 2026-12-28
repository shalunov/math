import IU11121RowsStripHull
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


def Panel (V : ZFCModel.{0}) (a u e : V.obj) :=
  ∀ z, V.mem z e ↔ V.mem z a ∧ ∃ x y, z = V.ordered x y ∧ V.mem x u

theorem panel_read (h : Panel V a u e) (x y : V.obj) :
    V.atPair e x y ↔ V.atPair a x y ∧ V.mem x u := by
  refine (h _).trans (and_congr_right fun _ => ?_)
  exact ⟨fun ⟨_,_,k,m⟩ => (ordered_inj (M := V) k).1.symm ▸ m,fun m => ⟨x,y,rfl,m⟩⟩

theorem panel_event (law : Law V i b μ p d ρ) (ma : V.mem a d) (mu : V.mem u b) :
    ∃ e, V.mem e d ∧ Panel V a u e := by
  obtain ⟨T,ct⟩ := V.cartesian u i
  have mt := law.2.1.2.2.1 _ ⟨_,_,mu,law.1.2.1.1.2.1,ct⟩
  obtain ⟨e,me,cap⟩ := cap_meas law.2.1.2.1 ma mt
  refine ⟨_,me,fun z => (cap _).trans (and_congr_right fun mz => ?_)⟩
  obtain ⟨x,y,_,my,rfl⟩ := (law.2.1.1 _).mp (event_subset law.2.1.2.1 ma _ mz)
  exact ⟨fun h => ⟨_,_,rfl,((prod_mem ct).mp h).1⟩,fun ⟨_,_,k,m⟩ =>
    (prod_mem ct).mpr ⟨(ordered_inj (M := V) k).1.symm ▸ m,my⟩⟩

theorem panel_unique (h : Panel V a u e) (k : Panel V a u t) : e = t :=
  V.laws.ext _ _ fun z => (h _).trans (k z).symm

theorem panel_measured (law : Law V i b μ p d ρ) (ma : V.mem a d) (mu : V.mem u b)
    (h : Panel V a u e) : V.mem e d := by
  obtain ⟨_,m,h'⟩ := panel_event law ma mu
  exact panel_unique h' h ▸ m

theorem panel_cylinder (box : ProdSet V.toSets i v a) (sub : V.sub u i) (h : Panel V a u e) :
    ProdSet V.toSets u v e := by
  intro z
  constructor
  · intro m
    obtain ⟨hit,x,y,rfl,mx⟩ := (h z).mp m
    exact ⟨_,_,mx,((prod_mem box).mp hit).2,rfl⟩
  rintro ⟨x,y,mx,my,rfl⟩
  exact (panel_read h x y).mpr ⟨(prod_mem box).mpr ⟨sub _ mx,my⟩,mx⟩

theorem box_unique (h : ProdSet V.toSets u v a) (k : ProdSet V.toSets u v e) : a = e :=
  V.laws.ext _ _ fun z => (h _).trans (k z).symm

def DirectedLe (V : ZFCModel.{0}) (rev : Bool) (x y : V.obj) :=
  if rev then V.sub y x else V.sub x y

theorem directed_sum {rev : Bool} (pr : Probability V.toSets i b μ)
    (ma : V.mem a b) (me : V.mem e b) (mt : V.mem t b)
    (mx : V.mem x b) (my : V.mem y b) (mz : V.mem z b)
    (ae : Add V.toSets (V.app μ a) (V.app μ e) (V.app μ t))
    (xy : Add V.toSets (V.app μ x) (V.app μ y) (V.app μ z))
    (ax : DirectedLe V rev (V.app μ a) (V.app μ x))
    (ey : DirectedLe V rev (V.app μ e) (V.app μ y)) :
    DirectedLe V rev (V.app μ t) (V.app μ z) := by
  have cut := pr.2.2.1
  cases rev
  · exact add_mono (cut _ ma) (cut _ me) (cut _ mt) (cut _ mx) (cut _ my) (cut _ mz) ae xy ax ey
  exact add_mono (cut _ mx) (cut _ my) (cut _ mz) (cut _ ma) (cut _ me) (cut _ mt) xy ae ax ey

theorem product_le (px : CutProduct V u x a) (py : CutProduct V u y e) (le : V.sub x y) :
    V.sub a e := by
  intro q hit
  obtain ⟨α,β,ha,hb,rfl⟩ := read_pos (px.2.2.1.2.1 _ hit).1
  obtain ⟨m,hm,h⟩ := (px.2.2.2 _ _ ha hb).mp hit
  exact (py.2.2.2 _ _ ha hb).mpr ⟨m,hm,h.trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (idx_mono px.2.1 py.2.1 hm le) (N.nonneg _)) hb.le)⟩

end
end IU11121.Spectra.FreshRows
