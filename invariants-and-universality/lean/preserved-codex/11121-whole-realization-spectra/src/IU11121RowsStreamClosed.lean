import IU11121RowsStreamRestriction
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

variable {step : EmbeddedStep it G₀ gen i κ}
variable {T₀ : (extension step.stage step.pref).obj}

theorem StreamTags.closed (full : StreamTags step L)
    (pr : V.Product V.omega V.two X) (code : OutputFormula ψ)
    (table : PrefixTable step ψ τ X L)
    {Y : (extension it.presentation gen).obj}
    (sy : Space (extension it.presentation gen) (extension it.presentation gen).omega Y)
    (mf : (extension it.presentation gen).Map (gen.name τ) Y Y) :
    StreamClosed (extension step.stage step.pref) (extension it.presentation gen)
      step.before (gen.name τ) := by
  let M := extension step.stage step.pref
  let W := extension it.presentation gen
  let j := check step.stage step.pref
  have bc := ground_change step.stage step.pref
  have bw := ground_change it.presentation gen
  obtain ⟨R,r⟩ := table
  intro a ma
  obtain ⟨z,mz,eq⟩ := full a ma
  have m := (sy _).mpr (step.base.stream ma)
  have out := (sy _).mp (mf.2 _ m).1
  have yes (x) (mx : V.mem x X) : M.atPair R (j z) (j x) ↔
      W.mem (check it.presentation gen x) (W.app (gen.name τ) (step.before a)) := by
    refine (r z x mz mx).trans ((code W (normalized it.presentation gen) _).trans ?_)
    change (∃ y, W.atPair (gen.name τ) (gen.name z) y ∧
      W.mem (check it.presentation gen x) y) ↔ _
    rw [eq]
    exact ⟨fun ⟨y,e,t⟩ => (map_at mf e).symm ▸ t,fun t => ⟨_,(mf.2 _ m).2,t⟩⟩
  obtain ⟨b,hb⟩ := M.cut (j X) (push R (M.env (j z)))
    (fun s => M.atPair (s 1) (s 2) (s 0)) (by sets16410)
  have sub : M.sub b (j X) := fun _ k => ((hb _).mp k).1
  have sub' : W.sub (step.before b) (check it.presentation gen X) := by
    rw [← step.ground]
    exact (step.base.sub _ _).mpr sub
  have e : step.before b = W.app (gen.name τ) (step.before a) := by
    apply (bw.subset_ext sub' (stream_subset (bw.streamProduct pr) out)).mpr
    intro x mx
    refine Iff.trans ?_ (yes x mx)
    rw [← step.ground]
    exact (step.base.mem _ _).trans ((hb _).trans (and_iff_right ((bc.mem _ _).mpr mx)))
  refine ⟨b,step.base.down_map ?_,e⟩
  rw [e,step.base.omega,step.base.two]
  exact out

theorem stream_club [Countable V.obj] (it : MeasuredIteration V Z V.omegaTwo) (gch : V.GCH)
    (gen : Generic it.order G₀) {Y F : (extension it.presentation gen).obj}
    (sy : Space (extension it.presentation gen) (extension it.presentation gen).omega Y)
    (mf : (extension it.presentation gen).Map F Y Y)
    (H : (extension it.presentation gen).obj) :
    ∃ C, Forcing.Club V.toSets V.omegaTwo C ∧
      ∀ i, V.mem i C → V.Cofinality V.omegaOne i → ∀ (κ) (step : EmbeddedStep it G₀ gen i κ),
        StreamRestriction (extension step.stage step.pref) (extension it.presentation gen)
          step.before H ∧
        StreamClosed (extension step.stage step.pref) (extension it.presentation gen)
          step.before F := by
  obtain ⟨τ,rfl⟩ := as_name gen F
  obtain ⟨σ,rfl⟩ := as_name gen H
  obtain ⟨book⟩ := calibration_table it
  obtain ⟨A,alph⟩ := stem_alphabet V
  obtain ⟨B,lab⟩ := tag_labels V it.presentation.carrier
  obtain ⟨φ,code⟩ := UniversalCode.aboveC 0 1
  obtain ⟨ψ,out⟩ := output_formula
  obtain ⟨X,pr⟩ := V.cartesian V.omega V.two
  have two : V.mem V.two V.omega := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have sx := prod_size (V:=V) ⟨V.omega_card,.inl rfl⟩ pr (V.refl_bound _)
    (sub_bound (V.omega_ord.1 _ two))
  obtain ⟨C,club,read⟩ := reflection_club book gch gen alph sx B φ
    (.mem 1 0) (.mem 0 2) ψ τ σ τ
  refine ⟨C,club,?_⟩
  intro i mi cf κ step
  obtain ⟨L,tags,t,u,w⟩ := read i mi κ step
  have full := tags.full gch (club.1 _ mi) cf alph code lab step
  obtain ⟨T,mat⟩ := tags.matrix code lab pr t
  exact ⟨mat.restrict full pr u,full.closed pr out w sy mf⟩

end
end IU11121.Spectra.FreshRows
