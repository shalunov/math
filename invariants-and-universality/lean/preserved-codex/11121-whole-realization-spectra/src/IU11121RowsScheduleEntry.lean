import IU11121RowsScheduleRead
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

structure EntryData (d : MeasuredIteration V Z J) (book : ScaleBook d)
    (r X f n p F h a S B : V.obj) : Prop where
  entry : V.atPair f n (stageRecord V p F h a S B)
  root : Forcing.Refines d.order p r
  active : V.sub F S
  inside : V.sub S J
  listed : ListedSupport V p S a
  ages : V.Map h F V.omega
  small : FiniteSet V F
  finite : FiniteSet V B
  decisions : ∃ D, V.atPair X n D ∧ V.sub B D ∧ PredenseBelow d.order p B
  queued : ∀ l p' F' h' a' S' B', V.mem l n →
    V.atPair f l (stageRecord V p' F' h' a' S' B') →
    ∀ i y, V.atPair a' i y → V.mem y n → V.mem i F
  start : n = V.empty → F = V.empty
  prior : ∀ l p' F' h' a' S' B', V.mem l n →
    V.atPair f l (stageRecord V p' F' h' a' S' B') →
      Forcing.Refines d.order p p' ∧ (n = V.succ l → Ages V F' h' F h ∧
        ∀ i, V.mem i F → MadeMove d book h p' p i)

theorem Schedule.entry (sc : Schedule D₀ book r X t f) (mn : V.mem n t) :
    ∃ p F h a S B, EntryData D₀ book r X f n p F h a S B := by
  obtain ⟨_,mf⟩ := sc.1
  obtain ⟨u,pu⟩ := prefix_exists V f n
  obtain ⟨p,F,h,a,S,B,D,eq,xd,pr,sf,sj,li,mh,fin,sb,fb,pred,queued,zero,prior⟩ :=
    sc.2 _ mn _ pu
  exact ⟨p,F,h,a,S,B,⟨eq ▸ (mf.2 _ mn).2,pr,sf,sj,li,mh,fin,fb,⟨D,xd,sb,pred⟩,
    fun _ _ _ _ _ _ _ l m => queued _ _ _ _ _ _ _ ((prefix_at pu).mpr ⟨m,l⟩),
    zero,fun _ _ _ _ _ _ _ l m => prior _ _ _ _ _ _ _ ((prefix_at pu).mpr ⟨m,l⟩)⟩⟩

theorem Schedule.unique (sc : Schedule D₀ book r X t f)
    (a : V.atPair f n (stageRecord V p₀ F₀ h₀ a₀ S₀ B₀))
    (b : V.atPair f n (stageRecord V p₁ F₁ h₁ a₁ S₁ B₁)) :
    p₀ = p₁ ∧ F₀ = F₁ ∧ h₀ = h₁ ∧ a₀ = a₁ ∧ S₀ = S₁ ∧ B₀ = B₁ := by
  obtain ⟨_,mf⟩ := sc.1
  exact record_inj ((map_at mf a).symm.trans (map_at mf b))

theorem Schedule.read (sc : Schedule D₀ book r X t f)
    (m : V.atPair f n (stageRecord V p F h a S B)) :
    EntryData D₀ book r X f n p F h a S B := by
  obtain ⟨_,mf⟩ := sc.1
  obtain ⟨p',F',h',a',S',B',e⟩ := sc.entry (pair_domain mf m).1
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := sc.unique m e.entry
  exact e

end
end IU11121.Spectra.FreshRows
