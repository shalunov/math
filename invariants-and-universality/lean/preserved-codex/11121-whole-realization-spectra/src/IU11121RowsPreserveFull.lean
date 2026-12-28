import IU11121RowsMissedZero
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

open IU11121 (Meas Pre ProdSet FirstMarginal)

theorem rank_mirror (std : StandardApp V) (Q : Data V V.omega X b c f μ) :
    ∃ i B ν p d ρ l w, Law V i B ν p d ρ ∧ RankMirror V X b μ i B ν l w := by
  obtain ⟨j,x,e,_,_,g,P⟩ := internal_product V V.two
  obtain ⟨l,rank⟩ := Q.rank_map
  obtain ⟨i,unit⟩ := unit_interval V (V.app μ X)
  obtain ⟨B,ν,lb,dist⟩ := uniform_distribution Q rank unit
  obtain ⟨p,d,z,ρ,ind⟩ := plane_law P.asData Q dist P.complete rank
  have ps : PlaneSample V j x e g i B ν p d z ρ := ⟨X,b,c,f,μ,l,Q,rank,unit,lb,dist,ind⟩
  obtain ⟨w,mw,back⟩ := rank_reader Q rank lb.1 unit
  obtain ⟨S,mS,zS,ok⟩ := ranks_ae std Q rank unit
  exact ⟨i,B,ν,p,d,ρ,l,w,⟨lb,ind.2.2.1,ind.2.2.2.1.1,rectangle_law P.asData ps,
    j,x,e,g,z,ps⟩,Q.probability,dist,mw,S,mS,zS,fun x mx no =>
    ⟨(ok x mx no).2,back x (ok x mx no).1⟩⟩

theorem no_violating_table : ¬ ViolatingTable := by
  rintro ⟨V,std,X,H,h,μ,q,b,c,f,v,⟨law,meet,mh,oh,mq⟩,pr⟩
  obtain ⟨i,B,ν,p,d,ρ,l,w,plane,r⟩ := rank_mirror std law
  obtain ⟨A,ma,rd⟩ := missed_plane std plane r (map_widen mh (fun _ m => law.field m)) pr.1
  have down := r.down (P₀ := fun z => AE V.toSets X b μ (fun x => ¬ MissedBy V h v x z))
    (missed_transpose plane r meet pr ma rd)
  have pos : IU11121.Positive V.toSets b μ X :=
    ⟨r.1.1.2.1,fun e => V.laws.empty_spec q (e ▸ mq)⟩
  obtain ⟨z,_,rule,S,ms,zero,ne⟩ := (pr.rule std r.1).and_ae r.1 down X pos
  obtain ⟨T,pt,no⟩ := uncovered_mass std law mh oh mq rule
  have sub : V.sub T S := fun x mx =>
    Classical.byContradiction fun n => ne _ (law.sub pt.1 _ mx) n (no _ mx)
  have le := IU11122.measure_mono r.1 pt.1 ms sub
  rw [zero] at le
  exact pt.2 (empty_bound (V := V) le)

variable [Countable V.obj]

theorem StageFrame.preserves_full (std : StandardApp V)
    (next : ∀ i, V.mem i J → V.mem (V.succ i) J)
    (fr : StageFrame book gen mk (FinalModel gen) (finalMap gen) (finalFilter gen)) :
    CarriesFull (Before book gen mk) (FinalModel gen) fr.lift (Before book gen mk).omega :=
  Classical.byContradiction fun n => no_violating_table (missed_program std next fr n)

end
end IU11121.Spectra.FreshRows
