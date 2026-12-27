import IU11121RecursiveReflection
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ i₁ t₁ A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ i₂ t₂ A₂ B₂ C₂ x₂ y₂ v₂ : W'.obj}
variable {z₁ : W.obj} {z₂ : W'.obj}
variable {b₁ μ₁ p₁ d₁ ρ₁ r₁ T₁ U₁ s₁ f₁ e₁ : W.obj}
         {b₂ μ₂ p₂ d₂ ρ₂ r₂ T₂ s₂ f₂ e₂ : W'.obj}

def Available (V : ZFCModel.{0}) (k l s : V.obj) :=
  ∀ m, V.InfiniteCard m → ¬ V.AtMost k m →
    ∃ w, V.sub w k ∧ ¬ V.AtMost w m ∧ ¬ FiniteSet V w ∧
      ∀ z, V.mem z w → ¬ V.mem z l ∧ ∀ n, ¬ V.mem (V.ordered z n) s

/-- The countable support depends on the program, before forming the
section functions, weights or the restriction. Every supported restriction
with the checked code bank admits exact evaluation, even for new codes. -/
def Reflections {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) :=
  ∀ i b μ p d ρ a, Law W i b μ p d ρ → W.mem a d →
    ∃ Q U n A B C s,
      ProdSet V.toSets V.omega V.omega Q ∧ ProdSet V.toSets V.omega Q U ∧ V.mem n V.omega ∧
      Program W i (R.old Q) (R.old U) A B C ∧ Decodes W i A B C (R.old n) a ∧
      Supported R s Q U A B C ∧
      ∃ f g w, Weights W i b μ p d ρ a f g w ∧
        (∃ (l : V.obj) (W' : ZFCModel.{0}) (S : RandomOver V W' l) (h : V.obj),
          V.sub s S.bits ∧ Subproduct R S h ∧ CodeSupport S ∧
          (Countable V.obj → Countable W'.obj) ∧ Available V k l s ∧
          ∃ I b' μ' p' d' ρ', Reflected R S Q U n i a A B C g w I b' μ' p' d' ρ') ∧
        ∀ (l : V.obj) (W' : ZFCModel.{0}) (S : RandomOver V W' l) (h : V.obj),
          V.sub s S.bits → Subproduct R S h → CodeSupport S →
          ∀ I b' μ' p' d' ρ', Law W' I b' μ' p' d' ρ' →
            Reflected R S Q U n i a A B C g w I b' μ' p' d' ρ'

theorem reflections (all : CodeSupport R) (avail : Restrictable R) : Reflections R := by
  intro i b μ p d ρ a h ma
  obtain ⟨Q,sq⟩ := V.cartesian V.omega V.omega
  obtain ⟨U,cube⟩ := V.cartesian V.omega Q
  have hq := lift_set_product R sq
  have hu := lift_set_product R cube
  rw [lift_omega] at hq hu
  obtain ⟨A,B,C,n,prog,hn,dec⟩ := code h.1.1 h.2.1 hq hu ma
  obtain ⟨n,mn,rfl⟩ := nat_old R hn
  obtain ⟨s,sup⟩ := support all sq cube prog
  obtain ⟨f,g,w,wt⟩ := weigh h ma
  refine ⟨Q,U,n,A,B,C,s,sq,cube,mn,prog,dec,sup,f,g,w,wt,?_,
    fun _ _ _ _ ss sp cs _ _ _ _ _ _ law' => reflect sq cube mn wt prog dec sup sp ss cs law'⟩
  obtain ⟨l,W',S,h',ss,sp,cs,ct⟩ := avail s sup.1 sup.2.1
  obtain ⟨I,b',μ',p',d',ρ',law'⟩ := law W'
  refine ⟨l,W',S,h',ss,sp,cs,ct,?_,I,b',μ',p',d',ρ',reflect sq cube mn wt prog dec sup sp ss cs law'⟩
  intro m inf big
  exact whole_free_block inf big (ZFCModel.trans sup.2.1 (small_omega inf)) sp.1
    (ZFCModel.trans sp.2.1 (small_omega inf))

/-- Scoped §11.12.1 milestone. No assertion about the law of omitted
rows *over* the restricted model is included in these comparisons. -/
theorem recursive_ground (cons : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧
      (V.InfiniteCard V.omega ∧ ¬ V.AtMost V.omegaOne V.omega) ∧
      (V.InfiniteCard V.omegaOne ∧ ¬ V.AtMost V.omegaTwo V.omegaOne) ∧
      ∀ k, ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W k,
        PairStage R ∧ (∃ i b μ p d ρ, Law W i b μ p d ρ) ∧ Reflections R := by
  obtain ⟨V,cv,fst,snd,extensions⟩ := projected_ground cons
  refine ⟨V,cv,fst,snd,?_⟩
  intro k
  obtain ⟨W,cw,R,stage⟩ := extensions k
  exact ⟨W,cw,R,stage,law W,reflections stage.2.1 stage.2.2.1⟩

end
end IU11121.Spectra.Recursive
