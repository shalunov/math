import IU11121RowsSuccessorRun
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

theorem last_or_next (_ord : V.Ordinal J) (sub : V.sub I J) (mi : V.mem i I) :
    Previous V I J i ∨ ∃ j, V.mem j I ∧ Previous V I j i := by
  by_cases a : ∃ j, V.mem j I ∧ V.mem i j
  · obtain ⟨A,rd⟩ := V.cut I (V.env i) (fun z => V.mem (z 1) (z 0)) (by sets16410)
    change ∀ j, V.mem j A ↔ V.mem j I ∧ V.mem i j at rd
    obtain ⟨u,mu⟩ := a
    obtain ⟨j,mj,least⟩ := V.laws.foundation _ (nonempty_set ((rd _).mpr mu))
    obtain ⟨k,l⟩ := (rd _).mp mj
    exact .inr ⟨j,k,mi,l,fun t mt tj it => least _ tj ((rd _).mpr ⟨mt,it⟩)⟩
  exact .inl ⟨mi,sub _ mi,fun u mu _ m => a ⟨u,mu,m⟩⟩

variable [Countable V.obj] {gen : Generic D₀.order G₀} {mk : V.mem k J}

theorem TapeCycle.final_tape (job : TapeCycle book K L I h A k τ p s f)
    (seed : StageSeed book gen mk L I h τ) (gs : s ∈ G₀)
    (bc : BaseChange V W ι) (std : StandardApp W) (inside : ContainsFilter V W ι G₀ H₁)
    (av : AvailableTape W H₁ (ι book.conditions) (ι K) (ι L) (ι I) (ι h) (ι A) (ι k) (ι τ) X₃) (settled : ∀ i, V.mem i I → Settled W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι i) X₃) :
    ∃ z, Pending W H₁ (ι book.conditions) (ι I) (ι L) (ι h) (ι f) (ι J) X₃ z ∧
      LastRun W H₁ (ι book.conditions) (ι K) (ι I) (ι A) (ι p) (ι J) z := by
  have sys := job.trials.lift bc
  obtain ⟨_,mh⟩ := job.trials.masks
  by_cases a : ∃ j, Previous V I J j
  · obtain ⟨j,pr⟩ := a
    have mj := job.index pr.1
    obtain ⟨fr⟩ := stage_frame book gen mj bc std (visible_all gen mj) inside
    obtain ⟨z,y,zc,e,yv,py,run⟩ := job.achieve seed gs fr pr.1 av (fun _ m _ => settled _ m)
    rw [← bc.app mh pr.1] at e
    exact ⟨z,(bc.predecessor.mpr pr).pending (bc.ord D₀.ord) sys zc e yv py,
      pr.congr bc D₀.ord run⟩
  obtain ⟨z,pend⟩ := pending_limit (G:=H₁) (C:=ι book.conditions) (f:=ι f)
    std (bc.ord D₀.ord) sys.small (bc.map mh)
    (fun _ m => (sys.row _ m).sub) av.start (by
      intro i mi _
      obtain ⟨u,m,rfl⟩ := (bc.members _ _).mp mi
      exact settled _ m)
  refine ⟨z,pend,?_⟩
  intro i pre
  obtain ⟨j,_,rfl⟩ := (bc.members _ _).mp pre.1
  exact (a ⟨j,bc.predecessor.mp pre⟩).elim

theorem TapeCycle.simultaneous (job : TapeCycle book K L I h A k τ p s f)
    (seed : StageSeed book gen mk L I h τ) (gs : s ∈ G₀)
    (bc : BaseChange V W ι) (std : StandardApp W) (inside : ContainsFilter V W ι G₀ H₁)
    (av : AvailableTape W H₁ (ι book.conditions) (ι K) (ι L) (ι I) (ι h) (ι A) (ι k) (ι τ) X₃) :
    ∃ z, InClosure W (ι L) X₃ z ∧
      ∀ i, V.mem i I → HasRun W H₁ (ι book.conditions) (ι K) (ι A) (ι p) (ι i) z := by
  have settled := job.fully_settled seed gs av bc std inside
  obtain ⟨z,pz,last⟩ := job.final_tape seed gs bc std inside av settled
  refine ⟨z,pz.1,?_⟩
  intro i m
  rcases last_or_next D₀.ord (fun _ a => job.index a) m with pre|⟨j,mj,pre⟩
  · exact last _ (bc.predecessor.mpr pre)
  have jJ := job.index mj
  obtain ⟨fr⟩ := stage_frame book gen jJ bc std (visible_all gen jJ) inside
  obtain ⟨w,val,run⟩ := job.successor_run seed gs fr mj av (fun _ l _ => settled _ l) pre
  obtain ⟨y,H,atH,ty,same⟩ := pz.2 _ ((bc.mem _ _).mpr mj) ((bc.mem _ _).mpr jJ)
  obtain ⟨v,_,_,eq⟩ := settled j mj
  have yw := (eq _ ty).trans (eq _ val).symm
  obtain ⟨_,mh⟩ := job.trials.masks
  rw [yw,← map_at (bc.map mh) atH] at same
  exact run.agree (job.trials.lift bc) ((bc.mem _ _).mpr m) ((bc.mem _ _).mpr mj)
    ((bc.mem _ _).mpr pre.2.1) same

end
end IU11121.Spectra.FreshRows
