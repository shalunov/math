import CompletedObstruction1796

/-! A single eligible Banach completion is obtained before all entries
of each proposed shorter list of named additive packages. -/
noncomputable section
namespace IU1796.WordHost
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector IU1796.Groups
open ZeroQuot
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {F : Subfield ℝ}

def Avoidance (m : Model G K fixedTheta) (sl : Slots M C.{u}) (h : Selector.Closed M)
    (k : ClosedWords M) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G)
    (p : F) (hp : 2 < p) : Prop :=
  ∀ j : Places.{u}, Has M j → ∀ L : W.{u}, Own M L →
    ∃ (V : Field.{u}) (q : ℚ) (f : Frame V q), Own M (tests V) ∧ Interpreted G (tests V) ∧
      BanachField q V ∧ 2 < (q : ℝ) ∧ (q : ℝ) < p.val ∧ Presents p.val (tests V) ∧
      Has M (cuts f) ∧ Code h G p.val (cuts f) ∧
      ∃ H : Selector.Host h G hf pw p hp (cuts f),
        AlgebraNames m sl hf H.P H.T ∧ ExactBalls G V k H.π ∧
        (∃ (d : Local M (tests V)) (s : Base G d), Bridge k s H) ∧
        ∀ i : j.toOrd.val.ToType, Has M i → ∀ D, Own M D → Same G (Raw.read L i) (pack D) →
          ¬ByMap G D (tests V) ∧ ¬Via G D F H.P H.T

theorem avoidance (gch : GCH.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ (m : Model G K fixedTheta)
      (sl : Slots M C.{u}) (h : Selector.Closed M) (k : ClosedWords M) (F : Subfield ℝ)
      (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F) (hp : 2 < p),
        Avoidance m sl h k hf pw p hp := by
  filter_upwards [chosen_low gch,countably fun q => diagonal (realize_good.{u} q),blocked.{u}]
    with M low r b G m sl h k F hf pw p hp j hj L hl
  obtain ⟨q,hq,hp'⟩ := exists_rat_btwn ((two_coe F).symm.trans_lt hp : 2 < p.val)
  obtain ⟨B,ownB,good,interp,no⟩ := low G q hq j hj L hl
  obtain ⟨V,q',f,rfl,bv,hq',lt,ownA,c,H,n,balls,link⟩ :=
    r q _ ownB good hq G m sl h k F hf pw p hp hp'
  have pr := presents_mono hq' lt.le (A := tests V) ⟨V,bv,rfl⟩
  obtain ⟨d,s,_⟩ := id interp
  have e := link d s
  exact ⟨V,q',f,ownB,interp,bv,hq',lt,pr,ownA,c,H,n,balls,⟨d,s,e⟩,
    fun i hi D hd a => ⟨no i hi D hd a,fun v => no i hi D hd a
      (b G h k F hf pw p hp _ H V d s e D v)⟩⟩

end IU1796.WordHost
