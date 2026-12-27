import IU11121RowsEscape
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


variable {x' b' c' f' g' L' U' I' X' Y' B' μ' : W.obj}
variable {c₀ f₀ b₁ c₁ f₁ g₁ r₁ : V.obj}
variable (R : RandomOver V W k) (G : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V j x b c f g)
include G P

variable {H l₀ : V.obj} {H' E' : W'.obj}
variable (pt : PairTests R U' j x b g l₀ H)
  (ps : PlaneSample V j x b g i B μ t D z ρ) (law : Law V i B μ t D ρ)
include pt ps law

theorem avoid_matrix (sp : Subproduct R R' p) (codes : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (sub : W'.sub H' (R'.old Q))
    (hm : V.mem m k) (outside : ¬ V.mem m l) (mA : V.Map A V.omega D)
    (safe : ∀ a : N V, ∀ u d, FiniteSubset V.toSets u V.omega → Cup V u A d →
      (∀ n, V.mem n u → W'.mem (R'.old (V.ordered a.val n)) H') →
      ¬ V.mem (frac 1 (a+1+1)) (V.app ρ d)) :
    ∃ a, V.mem a V.omega ∧ ∀ n, V.mem n V.omega → W'.mem (R'.old (V.ordered a n)) H' →
      ∃ r, PointTest R j x b z ρ (V.app H m) (V.app A n) r ∧ ¬ W.mem (R.old r) R.G := by
  obtain ⟨Z,U,mZ,zread⟩ := point_matrix R G P pt ps mA
  obtain ⟨mv,rv,cv,ctrl⟩ := zread m hm
  obtain ⟨A₀,m₀,eq₀⟩ := fixed_map (mZ.2 _ hm).1 V.omega
  obtain ⟨D₀,mD,wt⟩ := thin_planes law
  obtain ⟨Z₀,_,_,bound⟩ := point_matrix R G P pt ps mD
  obtain ⟨mr,br,_,cr⟩ := bound m hm
  have maps (a) (ma : V.mem a V.omega) : V.Map (V.app A₀ a) V.omega R.events := by
    rw [eq₀ a ma]
    exact mv
  obtain ⟨a,ma,no⟩ := omitted_avoid G sp codes sq sub m₀ mr maps outside
    (by
      intro w row a ma
      rw [eq₀ a ma]
      exact ⟨cr _ row _ ma,ctrl _ row⟩)
    (by
      intro z
      obtain ⟨a,ma,no⟩ := vanishing wt z
      exact ⟨a,ma,by rw [(br _ ma).2.1];exact no⟩)
    (by
      intro a u ma fin cov d cup
      rw [eq₀ a ma] at cup
      obtain ⟨v,mv,cu,ev⟩ := cv _ _ fin.1 cup
      rw [ev,(br _ ma).2.1]
      let N₀ : N V := ⟨a,ma⟩
      exact fraction_cap N.one_pos (N.one_pos.trans (gap_next N₀))
        (law.2.2.1.2.2.1 _ mv) (wt N₀) (safe N₀ u v fin cu cov))
  rw [eq₀ a ma] at no
  exact ⟨a,ma,fun n mn hit => ⟨_,rv n mn,no n mn hit⟩⟩

variable (arr : ArrayBit R U') (rp : RealPair R U' l₀ I' B' μ' X' Y')
  (sq : ProdSet V.toSets V.omega V.omega Q) (book : Catalog V Q L E C I F)
  (sp : Subproduct R R' p) (codes : CodeSupport R')
include arr rp sq book sp codes

theorem escape_windows (sh : W'.sub H' W'.omega)
    (big : ¬ FiniteSet V J) (inside : V.sub J k)
    (outside : ∀ m, V.mem m J → ¬ V.mem m l)
    (mA : V.Map A V.omega D)
    (da : ∀ n, V.mem n V.omega → ∀ x y, V.atPair (V.app A n) x y ↔
      V.mem x i ∧ V.mem y i ∧ Window V F I u n x y)
    (ha : 0 < α) (gap : α < β)
    (safe : ∀ s a, FiniteSubset V.toSets s V.omega → Cup V s A a →
      (∀ i, V.mem i s → W'.mem (R'.old i) H') → ¬ V.mem (frac α β) (V.app ρ a)) :
    ∃ m, V.mem m J ∧ ∀ n, V.mem n V.omega → W'.mem (R'.old n) H' →
      ¬ Window W (R.old F) (R.old I) (R.old u) (R.old n)
        (W.app X' (R.old m)) (W.app Y' (R.old m)) := by
  obtain ⟨m,mm,avoid⟩ := escape_matrix R G P pt ps law sp codes sq sh big inside outside mA ha gap safe
  obtain ⟨_,_,_,ev⟩ := point_matrix R G P pt ps mA
  refine ⟨m,mm,?_⟩
  intro n mn hit w
  have h := (ev _ (inside _ mm)).2.1 _ mn
  exact avoid _ _ mn hit h ((point_window R G P arr (pt.2.1 _ (inside _ mm))
    (inside _ mm) ps rp sq book mn h (da n mn)).mpr w)

theorem avoid_windows (sub : W'.sub H' (R'.old Q))
    (hm : V.mem m k) (outside : ¬ V.mem m l) (mA : V.Map A V.omega D)
    (da : ∀ n, V.mem n V.omega → ∀ x y, V.atPair (V.app A n) x y ↔
      V.mem x i ∧ V.mem y i ∧ Window V F I u n x y)
    (safe : ∀ a : N V, ∀ s d, FiniteSubset V.toSets s V.omega → Cup V s A d →
      (∀ n, V.mem n s → W'.mem (R'.old (V.ordered a.val n)) H') →
      ¬ V.mem (frac 1 (a+1+1)) (V.app ρ d)) :
    ∃ a, V.mem a V.omega ∧ ∀ n, V.mem n V.omega → W'.mem (R'.old (V.ordered a n)) H' →
      ¬ Window W (R.old F) (R.old I) (R.old u) (R.old n)
        (W.app X' (R.old m)) (W.app Y' (R.old m)) := by
  obtain ⟨a,ma,avoid⟩ := avoid_matrix R G P pt ps law sp codes sq sub hm outside mA safe
  refine ⟨a,ma,?_⟩
  intro n mn hit w
  obtain ⟨r,pr,no⟩ := avoid _ mn hit
  exact no ((point_window R G P arr (pt.2.1 _ hm) hm ps rp sq book mn pr (da n mn)).mpr w)

end
end IU11121.Spectra.FreshRows
