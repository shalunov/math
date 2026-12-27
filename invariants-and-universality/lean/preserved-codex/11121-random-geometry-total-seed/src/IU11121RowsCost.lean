import IU11121RowsCharts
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


theorem vertical_cost (R : RandomOver V W k) {i' b' μ' : W.obj}
    (law : Leb V.toSets i b μ) (law' : Leb W.toSets i' b' μ')
    (sq : ProdSet V.toSets V.omega V.omega Q) (book : Catalog V Q L J D f F) :
    ∃ A, V.Map A V.omega b ∧ Chart V F f V.one i A id id ∧
    ∀ u a, FiniteSubset V.toSets u V.omega → Cup V u A a →
    ∀ e', W.mem e' b' → (∀ j, V.mem j u → ∀ x, W.mem x i' →
      Window W (R.old F) (R.old f) (R.old V.one) (R.old j) x x → W.mem x e') →
    W.sub (R.old (V.app μ a)) (W.app μ' e') := by
  have pr := law.2.1
  have pr' := law'.2.1
  obtain ⟨A,mA,ch⟩ := straight_chart pr.1 (F := F) (f := f) (u := V.one) (i := i) (b := b) (V := V) (by
    intro j mj
    obtain ⟨a,_,ma,_,da,_⟩ := vertical_test R law law' sq book mj
    exact ⟨a,ma,da⟩)
  obtain ⟨A',mA',ch'⟩ := straight_chart pr'.1 (F := R.old F) (f := R.old f)
      (u := R.old V.one) (i := i') (b := b') (V := W) (by
    intro j mj
    obtain ⟨t,mt,rfl⟩ := nat_old R mj
    obtain ⟨_,a,_,ma,_,da,_⟩ := vertical_test R law law' sq book mt
    exact ⟨a,ma,da⟩)
  refine ⟨A,mA,ch,?_⟩
  intro u a fin cup e' me cover
  have h := ch
  have h' := ch'
  apply finite_cost pr pr' mA mA' _ (window_separated book h h') fin cup me
  · intro j mj z mz
    have mj' := (old_nat R _).mpr (fin.1 _ mj)
    obtain ⟨mx,w⟩ := (ch' _ mj' _).mp mz
    exact cover j mj z mx w
  intro j mj
  have mj' := (old_nat R _).mpr mj
  obtain ⟨t,t',mt,mt',dt,dt',eq⟩ := vertical_test R law law' sq book mj
  rw [test_unique pr.1 (mA.2 _ mj).1 mt (fun x mx => (ch _ mj x).trans (and_iff_right mx)) dt,
      test_unique pr'.1 (mA'.2 _ mj').1 mt' (fun x mx => (ch' _ mj' x).trans (and_iff_right mx)) dt']
  exact eq

theorem planar_cost (R : RandomOver V W k) {i' b' μ' p' d' ρ' : W.obj}
    (law : Law V i b μ p d ρ) (law' : Law W i' b' μ' p' d' ρ')
    (sq : ProdSet V.toSets V.omega V.omega Q) (book : Catalog V Q L J D f F) :
    ∃ A, V.Map A V.omega d ∧ PairChart V F f V.empty i A ∧
    ∀ u a, FiniteSubset V.toSets u V.omega → Cup V u A a →
    ∀ e', W.mem e' d' → (∀ j, V.mem j u → ∀ x y, W.mem x i' → W.mem y i' →
      Window W (R.old F) (R.old f) (R.old V.empty) (R.old j) x y → W.atPair e' x y) →
    W.sub (R.old (V.app ρ a)) (W.app ρ' e') := by
  have pr := law.2.2.1
  have pr' := law'.2.2.1
  obtain ⟨A,mA,ch⟩ := select_pair_chart (F := F) (f := f) (u := V.empty) (i := i) (b := d) (V := V) (by
    intro j mj
    obtain ⟨a,_,ma,_,da,_⟩ := planar_test R law law' sq book mj
    exact ⟨a,ma,da⟩)
  obtain ⟨A',mA',ch'⟩ := select_pair_chart (F := R.old F) (f := R.old f)
      (u := R.old V.empty) (i := i') (b := d') (V := W) (by
    intro j mj
    obtain ⟨t,mt,rfl⟩ := nat_old R mj
    obtain ⟨_,a,_,ma,_,da,_⟩ := planar_test R law law' sq book mt
    exact ⟨a,ma,da⟩)
  refine ⟨A,mA,ch,?_⟩
  intro u a fin cup e' me cover
  obtain ⟨_,_,h⟩ := pair_chart law.2.1.1 pr.1 mA ch
  obtain ⟨_,_,h'⟩ := pair_chart law'.2.1.1 pr'.1 mA' ch'
  apply finite_cost pr pr' mA mA' _ (window_separated book h h') fin cup me
  · intro j mj z mz
    have mj' := (old_nat R _).mpr (fin.1 _ mj)
    have mp := (W.laws.power_spec _ _).mp (pr'.1.1 _ (mA'.2 _ mj').1) _ mz
    obtain ⟨x,y,mx,my,rfl⟩ := (law'.2.1.1 _).mp mp
    exact cover j mj x y mx my ((ch' _ mj' _ _ mx my).mp mz)
  intro j mj
  have mj' := (old_nat R _).mpr mj
  obtain ⟨t,t',mt,mt',dt,dt',eq⟩ := planar_test R law law' sq book mj
  rw [pair_unique law.2.1.1 pr.1 (mA.2 _ mj).1 mt (ch _ mj) dt,
      pair_unique law'.2.1.1 pr'.1 (mA'.2 _ mj').1 mt' (ch' _ mj') dt']
  exact eq

end
end IU11121.Spectra.FreshRows
