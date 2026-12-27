import IU11121RowsTrace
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

def FixedAt {V W W' : ZFCModel.{0}} {k l : V.obj}
    (R : RandomOver V W k) (R' : RandomOver V W' l)
    (f : V.obj) (G A B C : W'.obj) (x y v : W.obj) (n d : V.obj) :=
  ∀ x' y' v', W'.atPair G x' y' → Truth W' A B C x' y' v' →
    Near R R' f d x x' → Near R R' f d y y' → (W.mem (R.old n) v ↔ W'.mem (R'.old n) v')

def Carries {V W W' : ZFCModel.{0}} {k l : V.obj}
    (R : RandomOver V W k) (R' : RandomOver V W' l)
    (L f : V.obj) (G A B C u : W'.obj) (T : W.obj) :=
  ∀ s t n d, V.mem s L → V.mem t L → V.mem n V.omega → V.mem d V.omega →
    (W.atPair T (W.ordered (R.old s) (R.old t)) (W.ordered (R.old n) (R.old d)) ↔
      ∃ x y v, W'.atPair G x y ∧ Truth W' A B C x y v ∧
        Probe W' (R'.old f) (R'.old d) (R'.old s) x ∧
        Probe W' (R'.old f) (R'.old d) (R'.old t) y ∧ (W'.mem (R'.old n) v ↔ u = W'.empty))

theorem carry (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (list : Lists V L)
    (sm : V.AtMost L V.omega) (f : V.obj) (G A B C u : W'.obj) :
    ∃ T, Carries R R' L f G A B C u T := by
  obtain ⟨J,hJ⟩ := V.cartesian L L
  obtain ⟨K,hK⟩ := V.cartesian J Q
  have qm := V.omega_square sq
  have jm := ZFCModel.trans (M := V) (product_bound hJ sq sm sm) qm
  have km := ZFCModel.trans (M := V) (product_bound hK sq jm qm) qm
  have zero := V.laws.infinity.1.1
  have pair := (prod_mem sq).mpr ⟨zero,zero⟩
  have ne := (prod_mem (V := V) hK).mpr ⟨(prod_mem (V := V) hJ).mpr ⟨list.empty,list.empty⟩,pair⟩
  have sq' := lift_set_product R' sq
  rw [lift_omega] at sq'
  obtain ⟨T',sub,tr⟩ := make_trace (lift_set_product R' hJ) sq' (lift_set_product R' hK)
    (R'.old f) G A B C u
  obtain ⟨T,mt⟩ := sp.raise cs km ⟨_,ne⟩ sub
  refine ⟨T,?_⟩
  intro s t n d hs ht hn hd
  rw [← lift_ordered R,← lift_ordered R,mt.edge,lift_ordered R',lift_ordered R']
  exact tr _ _ _ _ ((lift_mem R' _ _).mpr hs) ((lift_mem R' _ _).mpr ht)
    ((old_nat R' _).mpr hn) ((old_nat R' _).mpr hd)

def Test (V : ZFCModel.{0}) (L f x y v P N n d : V.obj) :=
  ∃ s t, V.mem s L ∧ V.mem t L ∧ Probe V f d s x ∧ Probe V f d t y ∧
    (V.mem n v → ¬ V.atPair N (V.ordered s t) (V.ordered n d)) ∧
    (¬ V.mem n v → ¬ V.atPair P (V.ordered s t) (V.ordered n d))

theorem test_iff {P D : W.obj} (list : Lists V L) (mf : V.Map f V.omega Q)
    (pos : Carries R R' L f G₂ A₂ B₂ C₂ W'.empty P)
    (neg : Carries R R' L f G₂ A₂ B₂ C₂ W'.one D)
    (hn : V.mem n V.omega) (hd : V.mem d V.omega) :
    Test W (R.old L) (R.old f) x₁ y₁ v₁ P D (R.old n) (R.old d) ↔
      FixedAt R R' f G₂ A₂ B₂ C₂ x₁ y₁ v₁ n d := by
  constructor
  · rintro ⟨s,t,ms,mt,hx,hy,pv,nv⟩ x y v xy tv nx ny
    obtain ⟨u,hu,rfl⟩ := (R.membership _ _).mp ms
    obtain ⟨w,hw,rfl⟩ := (R.membership _ _).mp mt
    have px := (probe_near mf hd hx).mpr nx
    have py := (probe_near mf hd hy).mpr ny
    constructor
    · intro h
      by_contra bad
      exact pv h ((neg _ _ _ _ hu hw hn hd).mpr
        ⟨x,y,v,xy,tv,px,py,iff_of_false bad (Forcing.one_ne W'.laws)⟩)
    intro h
    by_contra bad
    exact nv bad ((pos _ _ _ _ hu hw hn hd).mpr ⟨x,y,v,xy,tv,px,py,iff_of_true h rfl⟩)
  intro fix
  have mw := (lift_map R mf).1
  rw [lift_omega] at mw
  obtain ⟨s,ms,hx⟩ := probe_exists (list.lift R) mw ((old_nat R _).mpr hd) x₁
  obtain ⟨t,mt,hy⟩ := probe_exists (list.lift R) mw ((old_nat R _).mpr hd) y₁
  refine ⟨s,t,ms,mt,hx,hy,?_⟩
  obtain ⟨u,hu,rfl⟩ := (R.membership _ _).mp ms
  obtain ⟨w,hw,rfl⟩ := (R.membership _ _).mp mt
  rw [pos _ _ _ _ hu hw hn hd,neg _ _ _ _ hu hw hn hd]
  constructor
  · rintro h ⟨x,y,v,xy,tv,px,py,nv⟩
    exact Forcing.one_ne W'.laws (nv.mp ((fix _ _ _ xy tv
      ((probe_near mf hd hx).mp px) ((probe_near mf hd hy).mp py)).mp h))
  rintro h ⟨x,y,v,xy,tv,px,py,nv⟩
  exact h ((fix _ _ _ xy tv ((probe_near mf hd hx).mp px)
    ((probe_near mf hd hy).mp py)).mpr (nv.mpr rfl))

end
end IU11121.Spectra.FreshRows
