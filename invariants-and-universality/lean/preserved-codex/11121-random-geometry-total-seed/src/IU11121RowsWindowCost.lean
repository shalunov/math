import IU11121RowsMatrix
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


def WindowTable (V : ZFCModel.{0}) (i F I u A : V.obj) :=
  ∀ n, V.mem n V.omega → ∀ x y, V.atPair (V.app A n) x y ↔
      V.mem x i ∧ V.mem y i ∧ Window V F I u n x y

variable {i₂ b₂ μ₂ p₂ d₂ ρ₂ : W'.obj}

theorem plane_price (R' : RandomOver V W' l)
    (law : Law V i B μ t D ρ) (law' : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂)
    (sq : ProdSet V.toSets V.omega V.omega Q) (book : Catalog V Q L E C I F) :
    ∃ A, V.Map A V.omega D ∧ WindowTable V i F I V.empty A ∧
      ∀ u a, FiniteSubset V.toSets u V.omega → Cup V u A a → ∀ e, W'.mem e d₂ →
        (∀ j, V.mem j u → ∀ x y, W'.mem x i₂ → W'.mem y i₂ →
          Window W' (R'.old F) (R'.old I) (R'.old V.empty) (R'.old j) x y → W'.atPair e x y) →
        W'.sub (R'.old (V.app ρ a)) (W'.app ρ₂ e) := by
  obtain ⟨A,mA,ch,cost⟩ := planar_cost R' law law' sq book
  refine ⟨A,mA,?_,cost⟩
  intro n mn x y
  constructor
  · intro m
    have mp := (V.laws.power_spec _ _).mp (law.2.2.1.1.1 _ (mA.2 _ mn).1) _ m
    obtain ⟨mx,my⟩ := (prod_mem (V := V) law.2.1.1).mp mp
    exact ⟨mx,my,(ch _ mn _ _ mx my).mp m⟩
  exact fun ⟨mx,my,w⟩ => (ch _ mn _ _ mx my).mpr w

theorem slice_price (R' : RandomOver V W' l)
    (law : Law V i B μ t D ρ) (law' : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂)
    (sq : ProdSet V.toSets V.omega V.omega Q) (book : Catalog V Q L E C I F) :
    ∃ A, V.Map A V.omega D ∧ WindowTable V i F I V.one A ∧
      ∀ u a, FiniteSubset V.toSets u V.omega → Cup V u A a → ∀ e, W'.mem e b₂ →
        (∀ j, V.mem j u → ∀ y, W'.mem y i₂ →
          Window W' (R'.old F) (R'.old I) (R'.old V.one) (R'.old j) y y → W'.mem y e) →
        W'.sub (R'.old (V.app ρ a)) (W'.app μ₂ e) := by
  obtain ⟨S,mS,ch,cost⟩ := vertical_cost R' law.1 law'.1 sq book
  obtain ⟨T,hT⟩ := V.relate V.omega D (push S (V.env i))
    (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧ ProdSet V.toSets (z 3) a (z 1))
    (by unfold ProdSet;sets16410)
  obtain ⟨A,mA,ev⟩ := select hT (by
    intro n mn
    obtain ⟨e,me,pr,_⟩ := law_second law (mS.2 _ mn).1
    exact ⟨e,me,_,(mS.2 _ mn).2,pr⟩)
  have pr (n) (mn : V.mem n V.omega) : ProdSet V.toSets i (V.app S n) (V.app A n) := by
    obtain ⟨a,e,pa⟩ := ev n mn
    change V.atPair S n a at e
    rw [map_at mS e]
    exact pa
  refine ⟨A,mA,?_,?_⟩
  · intro n mn x y
    unfold Sets.atPair
    rw [prod_mem (V := V) (pr n mn),ch _ mn]
    obtain ⟨d,s,v,_,row⟩ := catalog_row book mn
    obtain ⟨_,_,_,_,_,mF,_⟩ := book
    change _ ∧ _ ∧ Window V F I V.one n y y ↔ _
    rw [window_iff mF row mn,window_iff mF row mn,
      and_iff_right (fun h => (Forcing.one_ne V.laws h).elim),
      and_iff_right (fun h => (Forcing.one_ne V.laws h).elim)]
  intro u a fin cup e me cov
  obtain ⟨v,mv,cv⟩ := slice_cup law.1.2.1.1 (sub_bound fin.1) mS fin.1
  obtain ⟨w,_,pw,eq⟩ := law_second law mv
  have ew : a = w := by
    apply V.laws.ext
    intro z
    rw [(cup_iff mA fin.1).mp cup,pw]
    constructor
    · rintro ⟨n,mn,m⟩
      obtain ⟨x,y,mx,my,rfl⟩ := (pr _ (fin.1 _ mn) _).mp m
      exact ⟨x,y,mx,((cup_iff mS fin.1).mp cv _).mpr ⟨_,mn,my⟩,rfl⟩
    rintro ⟨x,y,mx,my,rfl⟩
    obtain ⟨n,mn,m⟩ := ((cup_iff mS fin.1).mp cv _).mp my
    exact ⟨n,mn,(pr _ (fin.1 _ mn) _).mpr ⟨x,y,mx,m,rfl⟩⟩
  rw [ew,eq]
  exact cost _ _ fin cv _ me cov

end
end IU11121.Spectra.FreshRows
