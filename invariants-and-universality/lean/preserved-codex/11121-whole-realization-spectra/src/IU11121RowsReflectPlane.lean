import IU11121RowsReflectCantor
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

variable {it : MeasuredIteration V Z V.omegaTwo}

variable {gen : Generic it.order G₀} {θ χ : Formula}

theorem pairs_index (pr : V.Product V.two V.omega K) : V.Equinum K V.omega := by
  have two : V.mem V.two V.omega := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  apply antisymm (prod_size (V:=V) ⟨V.omega_card,.inl rfl⟩ pr
    (sub_bound (V.omega_ord.1 _ two)) (V.refl_bound _))
  obtain ⟨r,h⟩ := V.relate V.omega K (V.env V.empty)
    (fun s => s 1 = V.ordered (s 2) (s 0)) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select h (fun n m =>
    ⟨_,(pr _).mpr ⟨_,n,(two_iff V.laws _).mpr (.inl rfl),m,rfl⟩,rfl⟩)
  exact ⟨f,mf,fun i j m k e => (ordered_inj (M:=V)
    ((ev _ m).symm.trans (e.trans (ev _ k)))).2⟩

theorem BaseChange.plane_index (bc : BaseChange V W ι)
    (sq : V.Product V.two V.omega K) (pr : W.Product W.two W.omega A₁)
    (mh : V.Map h K V.omega) (inj : V.InjOn h K) (onto : V.Onto h K V.omega) :
    W.Map (ι h) A₁ W.omega ∧ W.InjOn (ι h) A₁ ∧ W.Onto (ι h) A₁ W.omega := by
  rw [← bc.square sq pr,← bc.omega]
  refine ⟨bc.map mh,bc.injOn mh inj,?_⟩
  intro x mx
  obtain ⟨u,mu,rfl⟩ := (bc.members _ _).mp mx
  obtain ⟨i,mi,rfl⟩ := onto u mu
  exact ⟨_,(bc.mem _ _).mpr mi,bc.app mh mi⟩

theorem plane_reflection [Countable V.obj] (it : MeasuredIteration V Z V.omegaTwo)
    (gch : V.GCH) (split : Forcing.Split V.toSets Z) (gen : Generic it.order G₀)
    {K X b c g μ Y e t u ν H : (extension it.presentation gen).obj}
    (sq : ProdSet (extension it.presentation gen).toSets (extension it.presentation gen).two
      (extension it.presentation gen).omega K)
    (P : Data (extension it.presentation gen) K X b c g μ)
    (Q : Data (extension it.presentation gen) (extension it.presentation gen).omega Y e t u ν)
    (full : MeetsPositive (extension it.presentation gen) b μ H) :
    ∃ i, V.mem i V.omegaTwo ∧ V.Cofinality V.omegaOne i ∧ ¬ V.mem i Z ∧
      ∃ step : EmbeddedStep it G₀ gen i .star,
        ∃ J, ProdSet (extension step.stage step.pref).toSets
          (extension step.stage step.pref).two (extension step.stage step.pref).omega J ∧
          ReflectsFull (extension step.stage step.pref) (extension it.presentation gen)
            step.before J H := by
  obtain ⟨A,pr⟩ := V.cartesian V.two V.omega
  obtain ⟨h,mh,inj,onto⟩ := pairs_index pr
  have bw := ground_change it.presentation gen
  obtain ⟨m,k,o⟩ := bw.plane_index pr sq mh inj onto
  obtain ⟨p,ln⟩ := lens_of P.alg.1 Q.alg.1 m k
  obtain ⟨T,mt,hit⟩ := full_reindex Q P ln o full
  obtain ⟨C,club,read⟩ := stream_reflection it gch gen Q mt
  obtain ⟨i,mic,cf,star⟩ := (split.2.2 _ club).2
  have mi := club.1 _ mic
  obtain ⟨step⟩ := star_step gen mi star
  let M := extension step.stage step.pref
  obtain ⟨J,sj⟩ := M.cartesian M.two M.omega
  obtain ⟨mm,ii,_⟩ := (ground_change step.stage step.pref).plane_index pr sj mh inj onto
  refine ⟨i,mi,cf,star,step,J,sj,?_⟩
  have reflect := read i mic cf .star step
  have sy : Space (extension it.presentation gen) (step.before M.omega) Y := by
    rw [step.base.omega];exact Q.alg.1
  have sx : Space (extension it.presentation gen) (step.before J) X := by
    rw [step.base.square sj sq];exact P.alg.1
  have l : Lens (extension it.presentation gen) (step.before M.omega) Y
      (step.before J) X (check it.presentation gen h) p := by
    rw [step.base.omega,step.base.square sj sq]
    exact ln
  exact ReflectsFull.project step.base sy sx (step.ground h) l reflect hit mm ii

end
end IU11121.Spectra.FreshRows
