import IU11121RowsStreamDecode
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

theorem PrefixWindow.decode [Countable V.obj] (w : PrefixWindow D₀ book i mi Q₀)
    (gen : Generic D₀.order G₀)
    (signals : StreamSignals V φ i w.table.conditions w.table.edges w.it.presentation.edges
      A X S q p τ w.it.presentation.carrier T) (sub : V.sub S i) :
    DecodeBit D₀ book G₀ T n x ↔ DecodeBit w.it w.table (PrefixFilter D₀ G₀ i) T n x := by
  refine exists_congr fun y => and_congr_right fun m => ?_
  obtain ⟨_,_,_,_,_,_,_,⟨_,sf,_,pat,_⟩,my,_⟩ := signals.observed m
  exact (w.seen gen (pat.2.1 _ my) (join_sub (V:=V) sf sub)).symm

theorem PrefixWindow.reader [Countable V.obj] (w : PrefixWindow D₀ book i mi Q₀)
    (gen : Generic D₀.order G₀)
    (g : Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i))
    (alph : StemAlphabet V A) (next : ∀ j, V.mem j i → V.mem (V.succ j) i)
    {a : (extension Q₀ g).obj} (ma : (extension Q₀ g).Map a
      (extension Q₀ g).omega (extension Q₀ g).two) :
    ∃ S, V.sub S i ∧ V.AtMost S V.omega ∧ ∀ K, V.sub S K → V.sub V.two K →
      ∀ L, TraceAlphabet V K A L → ∃ T, V.mem T L ∧
        ∀ n x, V.mem n V.omega → (DecodeBit D₀ book G₀ T n x ↔
          (extension Q₀ g).app a (check Q₀ g n) = check Q₀ g x) := by
  obtain ⟨τ,rfl⟩ := as_name g a
  have bc := ground_change Q₀ g
  rw [← bc.omega,← bc.two] at ma
  obtain ⟨p,gp,hp⟩ := map_condition Q₀ g ma
  obtain ⟨X,mx,vc⟩ := value_requirements Q₀ V.two p τ
  have den (n) (mn : V.mem n V.omega) :
      DenseBelow w.it.order p (V.app X n) := by
    have h := hp.requirements mn (vc _ mn)
    refine ⟨fun _ m => (w.refines _ _).mpr (h.1 _ m),?_⟩
    intro q qp
    obtain ⟨v,mv,vq⟩ := h.2 q ((w.refines _ _).mp qp)
    exact ⟨v,mv,(w.refines _ _).mpr vq⟩
  obtain ⟨φ,c⟩ := UniversalCode.aboveC 0 1
  have gw := w.generic g
  obtain ⟨q,gq,S,sc⟩ := generic_scheme w.table (φ:=φ) c alph next mx den gw gp
  refine ⟨S,sc.1,sc.2.1,?_⟩
  rintro K sub bit L ⟨B,box,b⟩
  obtain ⟨T,s,m,k⟩ := stream_signals alph.1 sc.2.1 sub bit box φ i w.table.conditions
    w.table.edges w.it.presentation.edges X q p τ w.it.presentation.carrier
  refine ⟨T,(b _).mpr ⟨s,m⟩,?_⟩
  intro n x mn
  exact (w.decode gen k sc.1).trans (stream_decode w.table c k sc gw mx vc w.carrier w.edges
    g gq gp ma mn)

end
end IU11121.Spectra.FreshRows
