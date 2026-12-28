import IU11121RowsCodedSchedule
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

variable {θ : Formula}

def TraceWitness (V : ZFCModel.{0}) (φ ψ θ : Formula)
    (Z C E B S e J w o A U R p K T b : V.obj) :=
  ∃ f X I, WrittenRun V φ ψ θ Z C E B S e p J X w o A U f ∧
    ScheduleSupport V f I ∧ V.sub I b ∧ TraceCode V θ J C E A R U f K T

theorem witnessD (V : ZFCModel.{0}) (φ ψ θ : Formula)
    (Z C E B S e J w o A U R p K T b : Nat) :
    V.D (fun z => TraceWitness V φ ψ θ (z Z) (z C) (z E) (z B) (z S) (z e) (z J)
      (z w) (z o) (z A) (z U) (z R) (z p) (z K) (z T) (z b)) := by
  unfold TraceWitness
  repeat' first | apply writtenD | apply scheduleSupportD | apply traceCodeD |
    apply D.sub | apply D.some | apply D.both

def LocatedRun (d : MeasuredIteration V Z J) (book : ScaleBook d) (φ ψ θ : Formula)
    (A U R p K T b : V.obj) :=
  TraceWitness V φ ψ θ Z book.conditions book.edges book.carriers book.scales
    d.presentation.edges J V.omega V.empty A U R p K T b

theorem LocatedRun.enlarge (w : LocatedRun D₀ book φ ψ θ A U R p K T b) (s : V.sub b a) :
    LocatedRun D₀ book φ ψ θ A U R p K T a := by
  obtain ⟨f,X,I,h,m,t,u⟩ := w
  exact ⟨f,X,I,h,m,join_sub (V:=V) t s,u⟩

theorem LocatedRun.bounded [Countable V.obj] (inf : V.InfiniteCard k) (nk : V.Next k J)
    (fr : MoveFormula .random φ) (fs : MoveFormula .star ψ) (cc : AboveFormula θ)
    (w : LocatedRun D₀ book φ ψ θ A U R p K T J) :
    ∃ b, V.mem b J ∧ LocatedRun D₀ book φ ψ θ A U R p K T b := by
  obtain ⟨f,X,I,h,m,t,u⟩ := w
  have sc := (written_iff fr fs cc book).mp h
  obtain ⟨L,_,sm,sl⟩ := sc.1.support
  have eq := V.laws.ext I L (fun i => (m i).trans (sl i).symm)
  obtain rfl := eq
  obtain ⟨b,mb,bd⟩ := bounded_part inf nk t (ZFCModel.trans sm (small_omega inf))
  exact ⟨b,mb,f,X,_,h,m,bd,u⟩

theorem LocatedRun.combine [Countable V.obj] (fr : MoveFormula .random φ)
    (fs : MoveFormula .star ψ) (cc : AboveFormula θ)
    (clock : CellClock V C R) (req : CellRequirements D₀ book R U)
    (a : LocatedRun D₀ book φ ψ θ A U R p K T K)
    (b : LocatedRun D₀ book φ ψ θ A U R q K T J) :
    ∃ s, Forcing.Refines D₀.order s p ∧ Forcing.Refines D₀.order s q := by
  obtain ⟨f,X,I,h,m,t,u⟩ := a
  obtain ⟨g,Y,L,j,_,_,v⟩ := b
  exact ((written_iff fr fs cc book).mp h).compatible
    ((written_iff fr fs cc book).mp j) clock req cc u v (fun _ e _ => t _ ((m _).mpr e))

end
end IU11121.Spectra.FreshRows
