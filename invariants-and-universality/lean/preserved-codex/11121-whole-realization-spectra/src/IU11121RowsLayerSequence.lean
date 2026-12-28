import IU11121RowsLayerRule
import IU11121RowsSimultaneousFusion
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

def LayerSchedule (d : MeasuredIteration V Z J) (book : ScaleBook d) (r X A R f : V.obj) :=
  Schedule d book r X V.omega f ∧ ∀ n, V.mem n V.omega → ∀ u, Forcing.Prefix V.toSets f n u →
    Supplement d book A R X n u (V.app f n)

theorem layer_sequence [Countable V.obj] (d : MeasuredIteration V Z J) (book : ScaleBook d)
    (alph : StemAlphabet V A) (req : Requirements d R)
    (next : ∀ i, V.mem i J → V.mem (V.succ i) J) (hr : d.order.valid r)
    (mx : V.Map X V.omega Y) (dense : ∀ n, V.mem n V.omega →
      DenseBelow d.order r (V.app X n)) :
    ∃ f, LayerSchedule d book r X A R f := by
  obtain ⟨φ,fr⟩ := UniversalCode.moveC .random 0 1 2 3 4 5
  obtain ⟨ψ,fs⟩ := UniversalCode.moveC .star 0 1 2 3 4 5
  obtain ⟨θ,c⟩ := UniversalCode.aboveC 0 1
  have cc : AboveFormula θ := c
  have read (n f) (hist : History V (LayerRule V φ ψ θ) (layerEnv d book r X A R) n f) :
      Schedule d book r X n f :=
    ⟨hist.1,fun _ m _ h => ((layer_iff fr fs cc book).mp (hist.step m h)).1⟩
  obtain ⟨f,hist⟩ := dependent_history (σ:=layerEnv d book r X A R)
    (layerStepD V φ ψ θ) V.omega_ord (by
      intro n mn f h
      have sc := read _ _ h
      suffices ex : ∃ y, Scheduled d book r X n f y ∧ Supplement d book A R X n f y from
        ⟨ex.choose,(layer_iff fr fs cc book).mpr ex.choose_spec⟩
      let a : Iℕ V := ⟨n,mn⟩
      rcases eq_or_lt_of_le (ProductSpace.N.nonneg a) with e|pos
      · have en : n = V.empty := congrArg Subtype.val e.symm
        subst n
        obtain ⟨_,mf⟩ := sc.1
        exact layered_zero A R book hr mf (mx.2 _ mn).2 (dense _ mn)
      obtain ⟨b,e⟩ := internal_gap (ge_one pos)
      rw [add_comm] at e
      have en : n = V.succ b.val := (congrArg Subtype.val e).trans (next_val b)
      rw [en] at sc ⊢
      have m := V.laws.infinity.1.2 _ b.num
      exact layered_next alph req b.num next sc (mx.2 _ m).2 (dense _ m))
  exact ⟨f,read _ _ hist,fun _ m _ h => ((layer_iff fr fs cc book).mp (hist.step m h)).2⟩


theorem LayerSchedule.read (sc : LayerSchedule D₀ book r X A R f)
    (e : EntryData D₀ book r X f n p F h a S B) :
    ∃ D L Y, V.atPair X n D ∧ Patterns V A F D L Y ∧ PatternRead D₀ book p L Y ∧
      ∀ l p' F' h' a' S' B', V.atPair f l (stageRecord V p' F' h' a' S' B') →
        n = V.succ l → ∀ i, V.mem i F → ∃ H, AsksFor V R p' n i H ∧ LayerRead D₀ book A F H p i := by
  obtain ⟨_,mf⟩ := sc.1.1
  obtain ⟨u,pu⟩ := prefix_exists V f n
  obtain ⟨p',F',h',a',S',B',D,L,Y,rec',k,pat,rp,hist⟩ := sc.2 n (pair_domain mf e.entry).1 u pu
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := record_inj ((map_at mf e.entry).symm.trans rec')
  refine ⟨D,L,Y,k,pat,rp,?_⟩
  intro l w t j k v b m s
  have lt : V.mem l n := s.symm ▸ (V.mem_succ _ _).mpr (.inr rfl)
  exact hist _ _ _ _ _ _ _ ((prefix_at pu).mpr ⟨m,lt⟩) s

end
end IU11121.Spectra.FreshRows
