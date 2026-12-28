import IU11121RowsSignalValue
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

theorem LayerSchedule.trace [Countable V.obj] (sc : LayerSchedule D₀ book r X A U f)
    (clock : CellClock V C R) (req : CellRequirements D₀ book R U)
    (code : AboveFormula φ) (re : Records D₀ book r X f g)
    (tr : TraceCode V φ J book.conditions book.edges A R U f K T) :
    TraceOn D₀ book R g K T := by
  rintro i mk ⟨a,da⟩
  obtain ⟨_,_,_,_,_,e⟩ := re a.val a.num
  obtain ⟨b,hb⟩ := sc.1.first_age (α:=a) e da
  refine ⟨b,?_⟩
  intro l le x key mi G gen along
  obtain ⟨_,_,_,_,_,earlier⟩ := re _ l.num
  obtain ⟨_,_,_,_,_,later⟩ := re _ (V.laws.infinity.1.2 _ l.num)
  obtain ⟨m,hm⟩ := internal_gap le
  have age := sc.1.every_age hb (m+1)
  rw [← add_assoc,← hm,next_val] at age
  have act := (pair_domain later.ages ((sc.1.age later).mp age)).1
  have pref : ∀ u, Forcing.Prefix V.toSets (V.app g (V.succ l.val)) i u → u ∈ G := by
    rw [← next_val]
    exact along (l+1)
  rw [sc.signal_value clock req code earlier later mi act key gen pref]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr (tr.at.trans (and_iff_right mk)).symm Iff.rfl)

theorem LayerSchedule.compatible [Countable V.obj]
    (sc : LayerSchedule D₀ book r X A U f) (other : LayerSchedule D₀ book s Y A U h)
    (clock : CellClock V C R) (req : CellRequirements D₀ book R U)
    (code : AboveFormula φ)
    (l : TraceCode V φ J book.conditions book.edges A R U f K T)
    (w : TraceCode V φ J book.conditions book.edges A R U h K T)
    (common : ∀ i, (∃ n p F h' a S B, V.atPair f n (stageRecord V p F h' a S B) ∧ V.mem i S) →
      (∃ n p F h' a S B, V.atPair h n (stageRecord V p F h' a S B) ∧ V.mem i S) → V.mem i K) :
    ∃ q, Forcing.Refines D₀.order q r ∧ Forcing.Refines D₀.order q s := by
  obtain ⟨g,mg,a⟩ := sc.1.sequence
  obtain ⟨k,mk,b⟩ := other.1.sequence
  change Records D₀ book r X f g at a
  change Records D₀ book s Y h k at b
  have left := a.run sc.1 mg
  have ag : CellAgreement D₀ g k := by
    apply traces_agree left clock (sc.trace clock req code a l) (other.trace clock req code b w)
    rintro i ⟨n,u⟩ ⟨m,v⟩
    obtain ⟨_,_,_,_,_,d⟩ := a _ n.num
    obtain ⟨_,_,_,_,_,e⟩ := b _ m.num
    exact common i ⟨_,_,_,_,_,_,_,d.entry,(d.listed.1 _).mpr u⟩
      ⟨_,_,_,_,_,_,_,e.entry,(e.listed.1 _).mpr v⟩
  obtain ⟨q,qa,qb⟩ := left.compatible (b.run other.1 mk) ag
  obtain ⟨_,_,_,_,_,d⟩ := a _ (0 : Iℕ V).num
  obtain ⟨_,_,_,_,_,e⟩ := b _ (0 : Iℕ V).num
  exact ⟨q,(qa 0).trans d.root,(qb 0).trans e.root⟩

end
end IU11121.Spectra.FreshRows
