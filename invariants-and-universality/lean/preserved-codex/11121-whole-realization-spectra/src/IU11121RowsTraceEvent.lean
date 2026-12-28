import IU11121RowsBinaryTrace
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

def TraceEvent (V : ZFCModel.{0}) (Y T i U : V.obj) :=
  ∀ w, V.mem w U ↔ V.mem w Y ∧ ∃ v, V.mem v T ∧ V.Map v i V.two ∧ V.sub v w

theorem TraceEvent.local (e : TraceEvent V Y T i U) :
    V.sub U Y ∧ Controls V Y U i := by
  have move (x y) (my : V.mem y Y) (eq : ∀ k v, V.mem k i → (V.atPair x k v ↔ V.atPair y k v))
      (mx : V.mem x U) : V.mem y U := by
    obtain ⟨_,v,mv,vm,sub⟩ := (e _).mp mx
    refine (e _).mpr ⟨my,v,mv,vm,?_⟩
    intro z mz
    obtain ⟨k,mk,rfl⟩ := vm.1 _ mz
    exact (eq _ _ mk).mp (sub _ mz)
  exact ⟨fun _ m => ((e _).mp m).1,fun x y mx my eq =>
    ⟨move x y my eq,move y x mx (fun _ _ m => (eq _ _ m).symm)⟩⟩

theorem event_sequence (P : Data V V.omega Y b c g μ) (T : V.obj) :
    ∃ f, V.Map f V.omega b ∧ ∀ i, V.mem i V.omega → TraceEvent V Y T i (V.app f i) := by
  obtain ⟨r,h⟩ := V.relate V.omega b (push Y (push T (V.env V.two)))
    (fun s => ∀ w, V.mem w (s 1) ↔ V.mem w (s 2) ∧ ∃ v, V.mem v (s 3) ∧
      V.Map v (s 0) (s 4) ∧ V.sub v w) (by sets16410)
  change V.Rel V.omega b r (TraceEvent V Y T) at h
  apply select h
  intro i mi
  obtain ⟨U,hU⟩ := V.cut Y (push T (push i (V.env V.two)))
    (fun s => ∃ v, V.mem v (s 1) ∧ V.Map v (s 2) (s 3) ∧ V.sub v (s 0)) (by sets16410)
  change TraceEvent V Y T i U at hU
  exact ⟨U,P.field ((P.led.1 _).mpr ⟨hU.local.1,i,
    ⟨V.omega_ord.1 _ mi,finite_num V mi⟩,hU.local.2⟩),hU⟩

theorem BinaryTrace.transport (tr : BinaryTrace V S T) (sy : Space V V.omega Y)
    (sub : V.sub S Y) (mi : V.mem i V.omega) (ta : Table V i S A)
    (bc : BaseChange V W ι) (sw : Space W W.omega A₁) (e : TraceEvent W A₁ (ι T) (ι i) H₁) :
    Table W (ι i) H₁ (ι A) := by
  intro a
  constructor
  · intro m
    obtain ⟨v,mv,rfl⟩ := (bc.members _ _).mp m
    obtain ⟨vm,w,mw,vw⟩ := (ta _).mp mv
    have wm := (sw _).mpr (bc.stream ((sy _).mp (sub _ mw)))
    have tm := (bc.mem _ _).mpr ((tr v).mpr ⟨⟨_,mi,vm⟩,w,mw,vw⟩)
    have sub' := (bc.sub _ _).mpr vw
    exact ⟨bc.bits vm,_,(e _).mpr ⟨wm,_,tm,bc.bits vm,sub'⟩,sub'⟩
  rintro ⟨am,w,mw,aw⟩
  obtain ⟨wm,v,mv,vm,vw⟩ := (e _).mp mw
  obtain rfl := sub_unique am vm ((sw _).mp wm) aw vw
  obtain ⟨v',old,rfl⟩ := (bc.members _ _).mp mv
  rw [← bc.two] at vm
  exact (bc.mem _ _).mpr ((ta _).mpr ⟨bc.down_map vm,((tr _).mp old).2⟩)

end
end IU11121.Spectra.FreshRows
