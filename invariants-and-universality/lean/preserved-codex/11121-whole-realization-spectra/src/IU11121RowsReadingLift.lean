import IU11121RowsBoardReadback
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

variable {G₃ D₃ : W.obj}

theorem BaseChange.count (bc : BaseChange V W ι) (si : V.AtMost I V.omega) :
    W.AtMost (ι I) W.omega := by
  rw [← bc.omega]
  exact bc.bound si

theorem BaseChange.trace_small (bc : BaseChange V W ι) (tr : SmallTrace V I B T) :
    SmallTrace W (ι I) (ι B) (ι T) := by
  refine ⟨bc.count tr.1,?_⟩
  intro z m
  obtain ⟨z,mz,rfl⟩ := (bc.members _ _).mp m
  obtain ⟨i,l,y,S,rfl,mi,ml,si,ss,fin,my⟩ := tr.2 _ mz
  exact ⟨ι i,ι l,ι y,ι S,by rw [bc.ordered,bc.ordered],(bc.mem _ _).mpr mi,
    (bc.nat _).mpr ml,(bc.sub _ _).mpr si,(bc.sub _ _).mpr ss,bc.finite fin,bc.map my⟩

theorem BaseChange.post_small (bc : BaseChange V W ι) (p : SmallPosts V I B Q) :
    SmallPosts W (ι I) (ι B) (ι Q) := by
  obtain ⟨_,m⟩ := p.1
  refine ⟨⟨_,bc.omega ▸ bc.map m⟩,?_⟩
  intro n old
  obtain ⟨n,mn,rfl⟩ := bc.naturals old
  rw [bc.app m mn]
  refine ⟨bc.finite (p.2 _ mn).1,?_⟩
  intro y old'
  obtain ⟨y,my,rfl⟩ := (bc.members _ _).mp old'
  obtain ⟨S,s,f,t⟩ := (p.2 _ mn).2 _ my
  exact ⟨ι S,(bc.sub _ _).mpr s,bc.finite f,bc.map t⟩

theorem ReadingInput.lift (d : ReadingInput V K J L I B C R T Q E A) (bc : BaseChange V W ι) :
    ReadingInput W (ι K) (ι J) (ι L) (ι I) (ι B) (ι C) (ι R) (ι T) (ι Q) (ι E) (ι A) := by
  obtain ⟨a,r,mA,k⟩ := d.trial
  refine ⟨bc.ord d.ord,(bc.sub _ _).mpr d.support,(bc.sub _ _).mpr d.later,bc.count d.indices,
    bc.count d.bits,bc.count d.stems,?_,bc.count d.cells,bc.trace_small d.trace,
    bc.post_small d.posts,⟨ι a,ι r,bc.map mA,?_⟩,?_⟩
  · intro x m
    obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp m
    exact bc.finite (d.finite _ mx)
  · intro i m
    obtain ⟨i,mi,rfl⟩ := (bc.members _ _).mp m
    rw [bc.app mA mi,← bc.omega]
    exact bc.map (k i mi)
  intro i m n old
  obtain ⟨i,mi,rfl⟩ := (bc.members _ _).mp m
  obtain ⟨n,mn,rfl⟩ := bc.naturals old
  rw [bc.app mA mi,bc.app (k _ mi) mn]
  exact bc.map (d.rows _ mi _ mn)

theorem CompiledBits.input (bits : CompiledBits D₀ book s h τ I B C R T Q)
    (alph : StemAlphabet V B) (fin : ∀ x, V.mem x B → FiniteSet V x)
    (cells : CellAlphabet V C) (se : V.sub E I) (trial : TrialIndex V K V.omega E b a A) :
    ReadingInput V K V.omega J I B C R T Q E A := by
  obtain ⟨box₀,box₁,m,_⟩ := trial
  have row (i) (mi : V.mem i E) := (box₁ _).mp (m.2 _ mi).1
  exact ⟨D₀.ord,bits.sub,se,bits.small,V.refl_bound _,alph.1,fin,cells.1,bits.trace,bits.posts,
    ⟨b,a,m,row⟩,fun _ mi _ mn => (box₀ _).mp ((row _ mi).2 _ mn).1⟩

end
end IU11121.Spectra.FreshRows
