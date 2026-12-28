import IU11121RowsQuerySyntax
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
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

theorem StreamFailure.reply (bad : StreamFailure V Y b c μ F) (std : StandardApp V)
    (law : Data V V.omega Y b c g μ) (ma : V.Map a V.omega c) (oa : V.Onto a V.omega c)
    (sp : AnswerSpace V X) (y f : V.obj) :
    ∃ D, V.sub D X ∧ Reply V Y b μ a f V.omegaOne F y D := by
  by_cases some : ∃ h E t u S, TapeQuery V Y b μ a f y h E t u S
  · obtain ⟨h,E,t,u,S,ar,mh,mt,cl,pos⟩ := some
    obtain ⟨T,mT,ev⟩ := output_predictor std law ma mt
    obtain ⟨H,K,⟨ch,hs,ph⟩,ky,sm,hit⟩ := bad.2 _ _ _ _ mh mT pos
    obtain ⟨w,cw⟩ := ch.list std oa
    obtain ⟨D,sub,fc,ks⟩ := sp.pack std law.alg.1 cw.1 ky sm
    refine ⟨D,sub,?_⟩
    intro h' E' t' u' S' query
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ar.rigid query.1
    have eq : S = S' := V.laws.ext _ _ fun x =>
      (cl.2.2 x).trans (query.2.2.2.1.2.2 x).symm
    subst S'
    refine ⟨w,H,fc,cw,hs,ph,?_⟩
    intro z x r mz mx e test out
    have my := law.sub ph.1 _ mz
    apply ks
    apply hit _ _ mz ((law.alg.1 _).mp mx) test
    have val := map_at bad.1 e
    rw [val]
    exact out.unique ((law.alg.1 _).mp (pair_domain bad.1 e).2)
      ((law.alg.1 _).mp (mT.1.2 _ my).1) (ev _ my)
  exact ⟨V.empty,fun _ m => (V.laws.empty_spec _ m).elim,
    fun h E t u S q => (some ⟨h,E,t,u,S,q⟩).elim⟩

def AnswerMap (V : ZFCModel.{0}) (Y b μ a f o F X r : V.obj) :=
  V.Map r Y (V.power X) ∧ ∀ y D, V.mem y Y → V.atPair r y D → Reply V Y b μ a f o F y D

theorem StreamFailure.answers (bad : StreamFailure V Y b c μ F) (std : StandardApp V)
    (law : Data V V.omega Y b c g μ) (ma : V.Map a V.omega c) (oa : V.Onto a V.omega c)
    (sp : AnswerSpace V X) (f : V.obj) :
    ∃ r, AnswerMap V Y b μ a f V.omegaOne F X r := by
  obtain ⟨p,hp⟩ := V.relate Y (V.power X)
    (push Y (push b (push μ (push a (push f (push V.omegaOne (V.env F)))))))
    (fun s => Reply V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    ((UniversalCode.replyC 5 6 7 8 9 10 11 0 1).asD std)
  obtain ⟨r,mr,ev⟩ := select hp (by
    intro y _
    obtain ⟨D,sub,h⟩ := bad.reply std law ma oa sp y f
    exact ⟨_,(V.laws.power_spec _ _).mpr sub,h⟩)
  exact ⟨r,mr,fun y _ m p => map_at mr p ▸ ev y m⟩

end
end IU11121.Spectra.FreshRows
