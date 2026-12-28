import IU11121RowsFieldRule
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

open IU11121 (Probability UnionOf AE)
open IU11122 (Observed obs_congr obs_not obs_and obs_const obs_imp)
variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}

def MissedBy (V : ZFCModel.{0}) (h v x z : V.obj) :=
  ∀ i, V.mem i V.omega → V.mem z (V.app v i) → ¬ V.mem x (V.app h i)

theorem uncovered_mass (std : StandardApp V) (law : Data V V.omega X b c f μ)
    (mh : V.Map h V.omega c) (oh : V.Onto h V.omega c) (mq : V.mem q (V.app μ X))
    (rule : FieldRule V h μ q (fun i => V.mem z (V.app v i))) :
    ∃ A, IU11121.Positive V.toSets b μ A ∧ ∀ x, V.mem x A → MissedBy V h v x z := by
  have pr := law.probability
  by_cases ne : ∃ i, V.mem i V.omega ∧ V.mem z (V.app v i)
  case neg =>
    refine ⟨X,⟨pr.1.2.1,fun e => ?_⟩,fun _ _ i m t => (ne ⟨i,m,t⟩).elim⟩
    rw [e] at mq
    exact V.laws.empty_spec _ mq
  obtain ⟨U,hu⟩ := V.cut c (push V.omega (push z (push v (V.env h))))
    (fun e => ∃ i, V.mem i (e 1) ∧ V.mem (e 2) (V.app (e 3) i) ∧ V.atPair (e 4) i (e 0))
    (by solveTree11121 std)
  have u (x) : V.mem x U ↔ ∃ i, V.mem i V.omega ∧ V.mem z (V.app v i) ∧ V.app h i = x := by
    refine (hu x).trans ⟨?_,?_⟩
    · rintro ⟨_,i,m,t,r⟩
      exact ⟨i,m,t,map_at mh r⟩
    rintro ⟨i,m,t,rfl⟩
    exact ⟨(mh.2 _ m).1,i,m,t,(mh.2 _ m).2⟩
  have uc : V.sub U c := fun _ m => ((hu _).mp m).1
  have sm := ZFCModel.trans (sub_bound uc) (field_small law (V.refl_bound _))
  obtain ⟨n,mn,tn⟩ := ne
  obtain ⟨p,mp,op⟩ := onto_of_small sm ⟨_,(u _).mpr ⟨n,mn,tn,rfl⟩⟩
  obtain ⟨d,md,inc,read⟩ := prefix_maps mp (by
    intro a b t ma mb cup
    have mt := (law.led.1 _).mpr (local_cup ((law.led.1 _).mp (uc _ ma))
      ((law.led.1 _).mp (uc _ mb)) cup)
    obtain ⟨i,mi,ti,rfl⟩ := (u a).mp ma
    obtain ⟨j,mj,tj,rfl⟩ := (u b).mp mb
    obtain ⟨k,mk,rfl⟩ := oh _ mt
    exact (u _).mpr ⟨k,mk,rule.2 _ _ _ mi mj mk cup ti tj,rfl⟩)
  have ub : V.sub U b := fun _ m => law.field (uc _ m)
  obtain ⟨B,mb,un⟩ := union_event pr.1 (map_widen mp ub)
  refine ⟨omitE V X B,⟨inO (sigma_field pr.1) pr.1.2.1 mb,?_⟩,?_⟩
  · intro no
    rw [← (complement_zero_iff pr mb).mp no] at mq
    obtain ⟨i,mi,a⟩ := (pr.2.2.2.2.2.2 d B (map_widen md ub) inc (prefix_un mp un read) q).mp mq
    obtain ⟨j,mj,tj,e⟩ := (u _).mp (md.2 _ mi).1
    rw [← e] at a
    exact rule.1 _ mj tj a
  intro x mx i mi t r
  obtain ⟨j,mj,e⟩ := op _ ((u _).mpr ⟨i,mi,t,rfl⟩)
  exact ((onO _ _ _ _).mp mx).2 ((un _).mpr ⟨j,mj,e.symm ▸ r⟩)

end
end IU11121.Spectra.FreshRows
