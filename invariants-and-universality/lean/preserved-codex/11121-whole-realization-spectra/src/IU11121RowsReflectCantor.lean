import IU11121RowsPathSelection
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

theorem stream_reflection [Countable V.obj] (it : MeasuredIteration V Z V.omegaTwo)
    (gch : V.GCH) (gen : Generic it.order G₀)
    {Y H b c g μ : (extension it.presentation gen).obj}
    (Q : Data (extension it.presentation gen) (extension it.presentation gen).omega Y b c g μ)
    (full : MeetsPositive (extension it.presentation gen) b μ H) :
    ∃ C, Forcing.Club V.toSets V.omegaTwo C ∧
      ∀ i, V.mem i C → V.Cofinality V.omegaOne i → ∀ (κ) (step : EmbeddedStep it G₀ gen i κ),
        ReflectsFull (extension step.stage step.pref) (extension it.presentation gen)
          step.before (extension step.stage step.pref).omega H := by
  let W := extension it.presentation gen
  let j := check it.presentation gen
  have std := normalized it.presentation gen
  have two : V.mem V.two V.omega := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  obtain ⟨U,⟨h,mh,inj⟩,words⟩ := function_alphabet (sub_bound (V.omega_ord.1 _ two))
  obtain ⟨f,mf,sel⟩ := path_selection std Y (j h) H
  obtain ⟨C,club,read⟩ := stream_club it gch gen Q.alg.1 mf H
  refine ⟨C,club,?_⟩
  intro i mi cf κ step X b c g μ P
  obtain ⟨⟨D,res⟩,cl⟩ := read i mi cf κ step
  let M := extension step.stage step.pref
  let u := check step.stage step.pref
  have bc := ground_change step.stage step.pref
  have index : WordIndex M (u U) (u h) := by
    have m : M.Map (u h) (u U) M.omega := by
      rw [← bc.omega]
      exact bc.map mh
    refine ⟨m,bc.injOn mh inj,?_⟩
    intro n v mn vm
    apply words M u bc _ _ mn
    unfold u
    rw [bc.two]
    exact vm
  have sel' : PathSelection W Y (step.before (u h)) H f := by
    unfold u
    rw [step.ground]
    exact sel
  obtain ⟨E,cap⟩ := intersection M.laws X D
  have meet := PathSelection.full step.base std index P Q full sel' cl res
  refine ⟨E,fun _ m => ((cap _).mp m).1,?_,?_⟩
  · intro A pos
    obtain ⟨x,mx,hx⟩ := meet A pos
    exact ⟨x,mx,(cap _).mpr ⟨P.sub pos.1 _ mx,hx⟩⟩
  intro x m
  obtain ⟨mx,hx⟩ := (cap _).mp m
  exact (res _ ((P.alg.1 _).mp mx)).mp hx

theorem ReflectsFull.project {Z' X' h' p' H' T' : W.obj}
    (bc : BaseChange V W ι)
    (law : Space W (ι L) Z') (cut : Space W (ι J) X') (e : ι h = h')
    (ln : Lens W (ι L) Z' (ι J) X' h' p')
    (reflects : ReflectsFull V W ι L T') (hit : ∀ w, W.mem w T' → W.mem (W.app p' w) H')
    (mh : V.Map h J L) (inj : V.InjOn h J) :
    ReflectsFull V W ι J H' := by
  subst h'
  intro X b c g μ P
  obtain ⟨Y,B,C,G,ν,Q⟩ := Data.for_bits V L
  obtain ⟨p,proj⟩ := lens_of P.alg.1 Q.alg.1 mh inj
  obtain ⟨H,sub,full,old⟩ := reflects _ _ _ _ _ Q
  obtain ⟨D,hd⟩ := V.cut X (push H (V.env p))
    (fun s => ∃ w, V.mem w (s 1) ∧ V.atPair (s 2) w (s 0)) (by sets16410)
  refine ⟨D,fun _ m => ((hd _).mp m).1,?_,?_⟩
  · intro A pos
    obtain ⟨S,ps,pre⟩ := lens_pos Q P proj pos
    obtain ⟨w,mw,hw⟩ := full _ ps
    obtain ⟨my,ma⟩ := (pre _).mp mw
    exact ⟨_,ma,(hd _).mpr ⟨(proj.mp.2 _ my).1,w,hw,(proj.mp.2 _ my).2⟩⟩
  intro x mx
  obtain ⟨_,w,hw,k⟩ := (hd _).mp mx
  have t := hit _ (old _ hw)
  rw [bc.view P.alg.1 Q.alg.1 proj cut law ln (sub _ hw),map_at proj.mp k] at t
  exact t

end
end IU11121.Spectra.FreshRows
