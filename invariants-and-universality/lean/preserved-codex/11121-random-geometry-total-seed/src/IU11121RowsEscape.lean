import IU11121RowsLimits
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


theorem fixed_map (ma : V.mem a b) (I : V.obj) :
    ∃ f, V.Map f I b ∧ ∀ i, V.mem i I → V.app f i = a := by
  obtain ⟨T,hT⟩ := V.relate I b (V.env a) (fun z => z 1 = z 2) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select hT (fun _ _ => ⟨a,ma,rfl⟩)
  exact ⟨f,mf,ev⟩

theorem first_column (R : RandomOver V W k) {H : W.obj} (sh : W.sub H W.omega)
    (sq : ProdSet V.toSets V.omega V.omega Q) :
    ∃ T, W.sub T (R.old Q) ∧ ∀ i, W.mem (R.old (V.ordered V.empty i)) T ↔ W.mem (R.old i) H := by
  obtain ⟨T,pr⟩ := W.cartesian (W.singleton W.empty) H
  refine ⟨T,?_,?_⟩
  · intro z m
    obtain ⟨a,b,ma,mb,rfl⟩ := (pr _).mp m
    obtain rfl := (Forcing.singleton_iff W.laws _ _).mp ma
    have w := lift_set_product R sq
    rw [lift_omega] at w
    exact (w _).mpr ⟨_,_,W.laws.infinity.1.1,sh _ mb,rfl⟩
  intro i
  rw [lift_ordered,lift_empty,prod_mem (V := W) pr,
    and_iff_right ((Forcing.singleton_iff W.laws _ _).mpr rfl)]

variable {x' b' c' f' g' L' U' I' X' Y' B' μ' : W.obj}
variable {c₀ f₀ b₁ c₁ f₁ g₁ r₁ : V.obj}
variable (R : RandomOver V W k) (G : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V j x b c f g)
include G P

variable {H l₀ : V.obj} {H' E' : W'.obj}
variable (pt : PairTests R U' j x b g l₀ H)
  (ps : PlaneSample V j x b g i B μ t D z ρ) (law : Law V i B μ t D ρ)
include pt ps law

theorem escape_matrix
    (sp : Subproduct R R' p) (codes : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (sh : W'.sub H' W'.omega)
    (big : ¬ FiniteSet V J) (inside : V.sub J k)
    (outside : ∀ m, V.mem m J → ¬ V.mem m l)
    (mA : V.Map A V.omega D) (ha : 0 < α) (gap : α < β)
    (safe : ∀ u a, FiniteSubset V.toSets u V.omega → Cup V u A a →
      (∀ i, V.mem i u → W'.mem (R'.old i) H') → ¬ V.mem (frac α β) (V.app ρ a)) :
    ∃ m, V.mem m J ∧ ∀ n r, V.mem n V.omega → W'.mem (R'.old n) H' →
      PointTest R j x b z ρ (V.app H m) (V.app A n) r → ¬ W.mem (R.old r) R.G := by
  obtain ⟨Z,U,mZ,zread⟩ := point_matrix R G P pt ps mA
  obtain ⟨A₀,m₀,eq₀⟩ := restrict_map mZ inside
  obtain ⟨a,ma,wt⟩ := plane_fraction law ha gap
  obtain ⟨D₀,mD,ed⟩ := fixed_map ma V.omega
  obtain ⟨Z₀,_,mZ₀,bound⟩ := point_matrix R G P pt ps mD
  obtain ⟨T,sub,edge⟩ := first_column R' sh sq
  have zero := V.laws.infinity.1.1
  obtain ⟨Y,mY⟩ := V.relate J R.events (push Z₀ (V.env V.empty))
    (fun u => ∃ s, V.atPair (u 2) (u 0) s ∧ V.atPair s (u 3) (u 1)) (by sets16410)
  obtain ⟨r,mr,er⟩ := select mY (by
    intro m mm
    have pre := (bound m (inside _ mm)).1
    exact ⟨_,(pre.2 _ zero).1,_,(mZ₀.2 _ (inside _ mm)).2,(pre.2 _ zero).2⟩)
  have val (m) (mm : V.mem m J) : V.app r m = V.app (V.app Z₀ m) V.empty := by
    obtain ⟨w,e,v⟩ := er _ mm
    change V.atPair Z₀ m w at e
    change V.atPair w V.empty (V.app r m) at v
    rw [← map_at mZ₀ e] at v
    exact (map_at (bound _ (inside _ mm)).1 v).symm
  have wt' (m) (mm : V.mem m J) : Weight α β (V.app R.ν (V.app r m)) := by
    rw [val m mm,((bound _ (inside _ mm)).2.1 _ zero).2.1,ed _ zero]
    exact wt
  have maps (m) (mm : V.mem m J) : V.Map (V.app A₀ m) V.omega R.events := by
    rw [eq₀ m mm]
    exact (zread m (inside _ mm)).1
  obtain ⟨m,mm,avoid⟩ := block_escapes G sp codes sq sub big inside outside m₀ mr maps
    (by
      intro m mm w row
      rw [eq₀ m mm,val m mm]
      exact ⟨(bound m (inside _ mm)).2.2.2 _ row _ zero,(zread m (inside _ mm)).2.2.2 _ row⟩)
    ha gap (by
      intro m mm hit
      have hb := ha.trans gap
      exact lt_irrefl _ ((frac_lt (A := α) (C := α) hb hb).mp (((wt' m mm) _).mp hit).2))
    (by
      intro m u mm fin cov d cup
      rw [eq₀ m mm] at cup
      obtain ⟨v,mv,cv,ev⟩ := (zread _ (inside _ mm)).2.2.1 _ _ fin.1 cup
      rw [ev]
      exact fraction_cap ha (ha.trans gap) (law.2.2.1.2.2.1 _ mv) (wt' _ mm)
        (safe _ _ fin cv (fun i mi => (edge i).mp (cov i mi))))
  refine ⟨m,mm,?_⟩
  intro n r mn hit test
  have no := avoid n mn ((edge _).mpr hit)
  rw [eq₀ m mm] at no
  obtain ⟨_,_,_,e,_,_,pe,_,_,read⟩ := (zread _ (inside _ mm)).2.1 n mn
  obtain ⟨_,_,_,v,_,_,pv,_,_,read'⟩ := test
  obtain rfl := pre_eq (V := V) pe pv
  exact fun h => no (read.mp (read'.mpr h))

end
end IU11121.Spectra.FreshRows
