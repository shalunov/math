import IU11121RowsRecursion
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

open IU16410.CohenRealization
variable {L₀ : GroundStep V} {σ : ℕ → V.obj}


def SufficientRank (V : ZFCModel.{0}) (L : GroundStep V) (e : ℕ → V.obj) (i h a : V.obj) :=
  V.Ordinal a ∧ ∃ B, RankStage V a B ∧ Enough V L e i h B

def BoxRule (V : ZFCModel.{0}) (L : GroundStep V) : GroundStep V :=
  fun e i h B => ∃ a, SufficientRank V L e i h a ∧ RankStage V a B ∧
    ∀ t, V.mem t a → ¬ SufficientRank V L e i h t

theorem sufficientD (d : StepCode V L₀) (ι : ℕ → ℕ) (i h a : ℕ) :
    V.D (fun z => SufficientRank V L₀ (fun n => z (ι n)) (z i) (z h) (z a)) :=
  (dRankOrdinal V a).both (D.some ((dRankStage V (a+1) 0).both
    (enoughD d (fun n => ι n+1) (i+1) (h+1) 0)))

theorem boxRuleD (d : StepCode V L₀) : StepCode V (BoxRule V L₀) := by
  intro ι i h B
  unfold BoxRule
  apply D.some
  exact (sufficientD d (fun n => ι n+1) (i+1) (h+1) 0).both ((dRankStage V 0 (B+1)).both
    (D.every ((D.atom V 0 1).imp (sufficientD d (fun n => ι n+2) (i+2) (h+2) 0).neg)))

theorem BoxRule.enough (box : BoxRule V L₀ σ i h B) : Enough V L₀ σ i h B := by
  obtain ⟨a,⟨_,C,rk,ok⟩,r,_⟩ := box
  have eq := V.laws.ext B C fun x => (r x).trans (rk x).symm
  exact eq.symm ▸ ok

theorem box_functional (d : StepCode V L₀) (e : ℕ → V.obj) :
    FunctionalStep V (BoxRule V L₀) e := by
  intro i h
  obtain ⟨b,W,ob,rw,ok⟩ := enough_exists d e i h
  obtain ⟨D,hD⟩ := V.cut (V.succ b) (push i (push h e)) _
    (sufficientD d (fun n => n+3) 1 2 0)
  have spec (a) : V.mem a D ↔ V.mem a (V.succ b) ∧ SufficientRank V L₀ e i h a := hD a
  have mb := (spec b).mpr ⟨(V.mem_succ b b).mpr (.inr rfl),ob,W,rw,ok⟩
  obtain ⟨a,ma,min⟩ := V.laws.foundation D (nonempty_set mb)
  obtain ⟨ab,good⟩ := (spec a).mp ma
  have least (t) (m : V.mem t a) (g : SufficientRank V L₀ e i h t) : False := by
    apply min _ m
    apply (spec _).mpr
    refine ⟨(V.mem_succ _ _).mpr (.inl ?_),g⟩
    exact ((V.mem_succ _ _).mp ab).elim (fun k => ob.1 _ k _ m) (fun k => k ▸ m)
  obtain ⟨B,rk,_⟩ := rank_stage_exists V a
  refine ⟨B,⟨a,good,rk,least⟩,?_⟩
  rintro C ⟨c,g,rc,l⟩
  have eq : c = a := by
    rcases V.ord_compare good.1 g.1 with s|m
    · rcases V.ord_compare g.1 good.1 with u|k
      · exact V.laws.ext _ _ fun z => ⟨s z,u z⟩
      exact (least _ k g).elim
    exact (l _ m good).elim
  subst c
  exact V.laws.ext _ _ fun z => (rc z).trans (rk z).symm

theorem rank_boxes (d : StepCode V L₀) (e : ℕ → V.obj) (ord : V.Ordinal J) :
    ∃ h U, (∃ S, V.Map h J S) ∧ (∀ j, V.mem j J → V.sub (V.app h j) U) ∧
      ∀ i, V.mem i J → ∀ f, (∃ r, V.Map f i r) →
        (∀ j, V.mem j i → V.mem (V.app f j) (V.app h j)) →
        (∃ y, L₀ e i f y) → ∃ y, V.mem y (V.app h i) ∧ L₀ e i f y := by
  obtain ⟨h,hist⟩ := history_exists (boxRuleD d) (box_functional d e) ord
  obtain ⟨S,mh⟩ := hist.1
  refine ⟨h,V.sUnion S,⟨S,mh⟩,fun j mj x mx =>
    (V.laws.union_spec _ _).mpr ⟨_,(mh.2 _ mj).1,mx⟩,?_⟩
  rintro i mi f ⟨r,mf⟩ bound
  obtain ⟨k,pre⟩ := prefix_exists V h i
  apply (hist.step mi pre).enough f
  refine ⟨⟨_,mf⟩,?_⟩
  intro j x at'
  have mj := (pair_domain mf at').1
  rw [← map_at mf at']
  exact ⟨_,(prefix_at pre).mpr ⟨(mh.2 _ (ord.1 _ mi _ mj)).2,mj⟩,bound _ mj⟩

end
end IU11121.Spectra.FreshRows
