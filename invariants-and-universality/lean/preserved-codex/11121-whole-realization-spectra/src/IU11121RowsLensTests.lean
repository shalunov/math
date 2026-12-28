import IU11121RowsRandomTest
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


variable {x' b' c' f' g' L' U' I' X' Y' B' μ' : W.obj}
variable {c₀ f₀ b₁ c₁ f₁ g₁ r₁ : V.obj}
variable (R : RandomOver V W k) (P₀ : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V j x b c f g)
include P₀ P

theorem view_tests (ps : PlaneSample V j x b g i B μ t D z ρ)
    (ls : Lens V R.bits R.space j x h w)
    (inside : ∀ n, V.mem n j → V.mem (V.app h n) s) (ma : V.Map A V.omega D) :
    ∃ F, V.Map F V.omega R.events ∧
      (∀ n, V.mem n V.omega → PointTest R j x b z ρ h (V.app A n) (V.app F n)) ∧
      (∀ u d, V.sub u V.omega → Cup V u F d →
        ∃ a, V.mem a D ∧ Cup V u A a ∧ V.app R.ν d = V.app ρ a) ∧
      ∀ n, V.mem n V.omega → Controls V R.space (V.app F n) s := by
  obtain ⟨⟨_,mz⟩,dist⟩ := sample_map ps
  obtain ⟨L,mL,pl⟩ := gather mz ma (c := b) (fun n mn => by
    obtain ⟨e,me,pr,_⟩ := dist.2 _ (ma.2 _ mn).1
    exact ⟨e,me,pr⟩)
  obtain ⟨v,mv,pv⟩ := gather ls.mp mL (c := R.events)
    (fun _ m => (ls.meas P₀ P).2 _ (mL.2 _ m).1)
  refine ⟨v,mv,?_,?_,?_⟩
  · intro n mn
    have me := (mL.2 _ mn).1
    obtain ⟨mr,er⟩ := ls.law P₀ P me (pv n mn)
    exact ⟨mr,er.trans (sample_mass dist (ma.2 _ mn).1 (pl n mn)).2,factor_event P₀.alg mr,
      _,_,me,pl n mn,ls,pv n mn,read_iff_filter P R P₀ me ls (pv n mn)⟩
  · intro u d su cd
    obtain ⟨a,m,ca⟩ := slice_cup dist.1.1 (sub_bound su) ma su
    obtain ⟨e,me,ce⟩ := slice_cup P.alg.2.1 (sub_bound su) mL su
    exact ⟨a,m,ca,((ls.law P₀ P me (union_pull mL mv pv su ce cd)).2).trans
      (sample_mass dist m (union_pull ma mL pl su ca ce)).2⟩
  intro n mn r d mr md agree
  have same : V.app w r = V.app w d := by
    apply V.map_ext ((P.alg.1 _).mp (ls.mp.2 r mr).1) ((P.alg.1 _).mp (ls.mp.2 d md).1)
    intro a mem
    have m := (ls.mh.2 _ mem).1
    have k := (agree _ _ (inside _ mem)).mpr (((P₀.alg.1 _).mp md).2 _ m).2
    exact (ls.view _ mr a mem).trans ((map_at ((P₀.alg.1 _).mp mr) k).trans (ls.view _ md a mem).symm)
  rw [pv n mn r,pv n mn d,and_iff_right mr,and_iff_right md,same]

end
end IU11121.Spectra.FreshRows
