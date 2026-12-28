import IU11121RowsSymmetry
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

theorem Often.and_ae (a : Often V b μ P₀) (pr : Probability V.toSets X b μ)
    (u : AE V.toSets X b μ Q₁) : Often V b μ (fun z => P₀ z ∧ Q₁ z) := by
  obtain ⟨t,mt,zt,h⟩ := u
  intro S pos
  by_contra n
  apply pos.2
  apply split_null V.laws pr pos.1 mt zt
  intro A ma da
  by_contra bad
  obtain ⟨x,mx,p⟩ := a A ⟨ma,bad⟩
  obtain ⟨m,o⟩ := (da x).mp mx
  exact n ⟨x,m,p,h _ (event_subset pr.1 pos.1 _ m) o⟩

def RankMirror (V : ZFCModel.{0}) (X b μ i d ν l f : V.obj) :=
  Probability V.toSets X b μ ∧ Distribution V X b μ l i d ν ∧ Meas V.toSets i d X b f ∧
  AE V.toSets X b μ (fun z => V.mem (V.app l z) i ∧ V.app f (V.app l z) = z)

theorem RankMirror.up (r : RankMirror V X b μ i d ν l f) (p : Often V b μ P₀) :
    Often V d ν (fun z => P₀ (V.app f z)) := by
  intro S pos
  obtain ⟨A,ma,u,e⟩ := r.2.1.2 _ pos.1
  obtain ⟨z,mz,k,_,eq⟩ := p.and_ae r.1 r.2.2.2 _ ⟨ma,e ▸ pos.2⟩
  exact ⟨_,((u z).mp mz).2,by change P₀ (V.app f (V.app l z));rw [eq];exact k⟩

theorem RankMirror.down (r : RankMirror V X b μ i d ν l f)
    (a : AE V.toSets i d ν (fun z => P₀ (V.app f z))) : AE V.toSets X b μ P₀ := by
  obtain ⟨s,ms,zs,h⟩ := a
  obtain ⟨A,ma,u,e⟩ := r.2.1.2 _ ms
  obtain ⟨B,mb,zb,k⟩ := r.2.2.2
  obtain ⟨C,un⟩ := union_set V A B
  obtain ⟨mc,zc⟩ := IU11121.Spectra.null_cup r.1 ma mb (e.symm.trans zs) zb un
  refine ⟨C,mc,zc,?_⟩
  intro x mx o
  obtain ⟨m,eq⟩ := k x mx (fun b => o ((un _).mpr (Or.inr b)))
  exact eq ▸ h _ m (fun a => o ((un _).mpr (Or.inl ((u _).mpr ⟨mx,a⟩))))

theorem FieldProgram.covered (program : FieldProgram V X b μ H h q v)
    (mx : V.mem x X) (hit : V.mem x H) : Often V b μ (fun z => ¬ MissedBy V h v x z) := by
  intro S pos
  obtain ⟨_,_,cover,rd⟩ := program.2 S pos
  obtain ⟨i,mi,t,a⟩ := cover _ mx hit
  obtain ⟨z,mz,b,_⟩ := rd _ _ _ mi mi mi
  exact ⟨z,mz,fun bad => bad i mi (b.mpr t) a⟩

end
end IU11121.Spectra.FreshRows
