import IU11121RowsPanelSignal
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

theorem LayerSchedule.signal_value [Countable V.obj] (sc : LayerSchedule D₀ book r X A U f)
    (clock : CellClock V C R) (req : CellRequirements D₀ book R U)
    (code : AboveFormula φ) (earlier : EntryData D₀ book r X f l p F h a S B)
    (later : EntryData D₀ book r X f (V.succ l) q F₁ h₁ a₁ S₁ B₁)
    (mi : V.mem i J) (active : V.mem i F₁) (key : QueryAt V R (V.succ l) x)
    (gen : Generic (D₀.stages i).forcing G₀)
    (along : ∀ u, Forcing.Prefix V.toSets q i u → u ∈ G₀) :
    gen.mem (check (book.table.code i mi) gen x) (gen.name (V.app p i)) ↔
      ∃ t y, t ∈ G₀ ∧ Signal V φ J book.conditions book.edges A R U f i l y ∧ Shows D₀ book t y := by
  obtain ⟨v,pv⟩ := prefix_exists V q i
  constructor
  · intro m
    obtain ⟨_,_,_,_,_,_,layer⟩ := sc.read later
    obtain ⟨H,k,lay⟩ := layer _ _ _ _ _ _ _ earlier.entry rfl i active
    obtain ⟨_,_,_,_,_,_,dp,_⟩ := ((later.prior _ _ _ _ _ _ _
      ((V.mem_succ _ _).mpr (.inr rfl)) earlier.entry).2 rfl).2 i active
    obtain ⟨T,pan⟩ := lay.panel code mi earlier.root.1 dp x
    have read := (cell_panel_read book code mi earlier.root.1 (req.2 _ _ _ _ k) key pan).2
    obtain ⟨t,y,gt,my,h⟩ := (read mi _ pv _ gen (along _ pv)).mp m
    exact ⟨t,y,gt,⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,earlier.entry,later.entry,
      active,key,k,pan,my⟩,h⟩
  rintro ⟨t,y,gt,⟨n,_,_,_,_,_,_,_,_,_,_,_,_,H,x',T,rfl,b,c,_,key',k,pan,my⟩,h⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := sc.1.unique earlier.entry b
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := sc.1.unique later.entry c
  obtain rfl := clock.same key key'
  have read := (cell_panel_read book code mi earlier.root.1 (req.2 _ _ _ _ k) key pan).2
  exact (read mi _ pv _ gen (along _ pv)).mpr ⟨t,y,gt,my,h⟩

end
end IU11121.Spectra.FreshRows
