import IU11121RowsFirstProjection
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

variable {D' Y' F' y' r' S' : W.obj}

theorem positive_freeze (std : StandardApp V) (law : Data V J Y b c g μ)
    (pos : IU11121.Positive V.toSets b μ S) (fin : FiniteSubset V.toSets K J) :
    ∃ H w, IU11121.Positive V.toSets b μ H ∧ V.sub H S ∧ V.Map w K V.two ∧
      ∀ z, V.mem z H → SameBits V K z w := by
  obtain ⟨X,sp⟩ := V.map_space K V.two
  have sx := finite_space fin.2 sp
  obtain ⟨p,mp,op⟩ := onto_of_small (finite_small sx)
    ((number_pos sx).mp (space_pos fin.2 sp))
  obtain ⟨R,h⟩ := V.relate V.omega b (push S (push K (V.env p))) (fun e =>
    ∀ z, V.mem z (e 1) ↔ V.mem z (e 2) ∧ SameBits V (e 3) z (V.app (e 4) (e 0)))
    (by unfold SameBits;solveTree11121 std)
  obtain ⟨a,ma,ev⟩ := select h (by
    intro i mi
    obtain ⟨A,mA,cy,_⟩ := cylinder law.alg fin ((sp _).mp (mp.2 _ mi).1)
    obtain ⟨B,cap⟩ := intersection V.laws S A
    refine ⟨B,law.cap pos.1 mA cap,?_⟩
    change ∀ z, V.mem z B ↔ V.mem z S ∧ SameBits V K z (V.app p i)
    intro z
    rw [cap,cy]
    exact and_congr_right fun m => and_iff_right (law.sub pos.1 _ m))
  change ∀ i, V.mem i V.omega → ∀ z, V.mem z (V.app a i) ↔
    V.mem z S ∧ SameBits V K z (V.app p i) at ev
  have un : UnionSeq V.toSets a S := by
    intro z
    refine ⟨fun m => ?_,fun ⟨i,mi,t⟩ => ((ev _ mi _).mp t).1⟩
    obtain ⟨w,mw,e⟩ := restrict_map (V:=V) ((law.alg.1 _).mp (law.sub pos.1 _ m)) fin.1
    obtain ⟨i,mi,rfl⟩ := op _ ((sp _).mpr mw)
    exact ⟨i,mi,(ev _ mi _).mpr ⟨m,fun _ k => (e _ k).symm⟩⟩
  by_contra fail
  apply pos.2
  exact (null_sequence law.probability ma (fun i mi => Classical.byContradiction fun n =>
    fail ⟨_,_,⟨(ma.2 _ mi).1,n⟩,fun _ t => ((ev _ mi _).mp t).1,
      (sp _).mp (mp.2 _ mi).1,fun _ t => ((ev _ mi _).mp t).2⟩) un).2

end
end IU11121.Spectra.FreshRows
