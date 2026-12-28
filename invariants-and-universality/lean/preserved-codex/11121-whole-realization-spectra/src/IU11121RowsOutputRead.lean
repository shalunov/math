import IU11121RowsOutputList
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

theorem WindowPoint.test (pt : WindowPoint V W ι J H H₁)
    (sp : Space W (ι J) Z') (evt : Local W (ι J) Z' A₁) :
    LocalTruth V W ι J H H₁ (fun x => W.mem (ι x) A₁) ↔ W.mem H₁ A₁ := by
  obtain ⟨_,L,fin,ctl⟩ := evt
  obtain ⟨K,kj,rfl⟩ := pt.bc.finite_sub fin.1 fin.2
  have fk : FiniteSubset V.toSets K J := ⟨kj,pt.bc.reflect_finite fin.2⟩
  have eq (x) (mx : V.mem x H) (s : SameBits W (ι K) (ι x) H₁) :
      W.mem (ι x) A₁ ↔ W.mem H₁ A₁ := by
    have mm := pt.bc.map (pt.bits x mx)
    rw [pt.bc.two] at mm
    exact ctrl_app sp fin.1 ctl ((sp _).mpr mm) ((sp _).mpr pt.value) s
  refine ⟨fun k => ?_,fun m => ⟨K,fk,fun _ mx s => (eq _ mx s).mpr m⟩⟩
  have l : LocalTruth V W ι J H H₁ (fun x => W.mem (ι x) A₁ ↔ W.mem H₁ A₁) := ⟨K,fk,eq⟩
  obtain ⟨_,_,m,e⟩ := (k.both l pt.bc).get pt
  exact e.mp m

theorem OutputMatch.read (out : OutputMatch V a v S t)
    (pt : WindowPoint V W ι V.omega H H₁) (hs : V.sub H S) (sy : V.sub S Y)
    (ag : AgreesField V W ι Y a a') (law' : Data W W.omega Z' b' c' g' μ')
    (ma' : W.Map a' W.omega c')
    (rd : ∀ n, V.mem n V.omega → ReadsAt pt (fun z => V.mem z (V.app v n))
      (W.atPair x₁ (ι n) W.one)) : OutputList W a' (ι t) H₁ x₁ := by
  intro i mi
  obtain ⟨n,mn,rfl⟩ := pt.bc.naturals mi
  rw [pt.bc.app out.1 mn]
  have j := (out.1.2 _ mn).1
  have evt := (law'.led.1 _).mp (ma'.2 _ ((pt.bc.nat _).mpr j)).1
  have sp := law'.alg.1
  rw [← pt.bc.omega] at evt sp
  rw [← pt.test sp evt,← (rd _ mn).2]
  have eq (x) (mx : V.mem x H) := (out.2 n mn x (hs _ mx)).trans
    (ag _ j x (sy _ (hs _ mx))).symm
  exact ⟨fun k => k.mono (fun _ mx => (eq _ mx).mp),fun k => k.mono (fun _ mx => (eq _ mx).mpr)⟩

end
end IU11121.Spectra.FreshRows
