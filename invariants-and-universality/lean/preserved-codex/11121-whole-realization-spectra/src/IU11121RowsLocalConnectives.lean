import IU11121RowsWindowPoint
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

variable {P₀ Q₁ : V.obj → Prop} {Q₂ : V.obj → V.obj → Prop}

theorem WindowPoint.negative (pt : WindowPoint V W ι J H H₁)
    (d : LocalTruth V W ι J H H₁ P₀ ∨ LocalTruth V W ι J H H₁ (fun x => ¬P₀ x)) :
    LocalTruth V W ι J H H₁ (fun x => ¬P₀ x) ↔ ¬LocalTruth V W ι J H H₁ P₀ := by
  refine ⟨?_,fun no => d.resolve_left no⟩
  intro a b
  obtain ⟨_,_,u,v⟩ := (a.both b pt.bc).get pt
  exact u v

theorem WindowPoint.bit (pt : WindowPoint V W ι J H H₁)
    (mi : V.mem i J) (v : V.obj) :
    LocalTruth V W ι J H H₁ (fun x => V.atPair x i v) ↔ W.atPair H₁ (ι i) (ι v) := by
  have fin : FiniteSubset V.toSets (V.singleton i) J := Forcing.finite_singleton V.laws mi
  have matchB (x) (m : V.mem x H)
      (eq : SameBits W (ι (V.singleton i)) (ι x) H₁) :
      V.atPair x i v ↔ W.atPair H₁ (ι i) (ι v) := by
    have l := eq _ ((pt.bc.mem _ _).mpr ((singleton_iff V.laws _ _).mpr rfl))
    rw [pt.bc.app (pt.bits x m) mi] at l
    constructor
    · intro h
      rw [map_at (pt.bits x m) h] at l
      exact l.symm ▸ (pt.value.2 _ ((pt.bc.mem _ _).mpr mi)).2
    intro h
    rw [map_at pt.value h] at l
    exact pt.bc.inject l ▸ ((pt.bits x m).2 _ mi).2
  constructor
  · intro pos
    have top : LocalTruth V W ι J H H₁
        (fun x => V.atPair x i v ↔ W.atPair H₁ (ι i) (ι v)) :=
      ⟨_,fin,matchB⟩
    obtain ⟨_,_,a,b⟩ := (pos.both top pt.bc).get pt
    exact b.mp a
  exact fun m => ⟨_,fin,fun _ h eq => (matchB _ h eq).mpr m⟩

theorem WindowPoint.some (pt : WindowPoint V W ι J H H₁) (std : StandardApp V)
    (law : Data V J Z b c g μ) (cnt : V.AtMost J V.omega) (ch : ProductClosed V Z c H)
    (ca : ClopenOn V J H A)
    (cf : ∀ i, V.mem i I → ClopenOn V J H (V.app f i))
    (cover : ∀ x, V.mem x H → (V.mem x A ↔ ∃ i, V.mem i I ∧ V.mem x (V.app f i))) :
    LocalTruth V W ι J H H₁ (fun x => V.mem x A) ↔
      ∃ i, V.mem i I ∧ LocalTruth V W ι J H H₁ (fun x => V.mem x (V.app f i)) := by
  constructor
  · intro h
    obtain ⟨K,fk,pick⟩ := uniform_window std law cnt ch ca cf (fun _ m => (cover _ m).mp)
    have top : LocalTruth V W ι J H H₁ (fun x => SameBits W (ι K) (ι x) H₁) :=
      ⟨K,fk,fun _ _ e => e⟩
    obtain ⟨x,mx,ax,eq⟩ := (h.both top pt.bc).get pt
    obtain ⟨i,mi,ev⟩ := pick _ mx ax
    exact ⟨i,mi,K,fk,fun _ my t => ev _ my (pt.same fk.1 mx my eq t)⟩
  rintro ⟨i,mi,t⟩
  exact t.mono fun _ m h => (cover _ m).mpr ⟨i,mi,h⟩

def Nearby (V : ZFCModel.{0}) (J H w A : V.obj) :=
  ∃ K, FiniteSubset V.toSets K J ∧ ∀ x, V.mem x H → SameBits V K x w → V.mem x A

theorem WindowPoint.nearby (pt : WindowPoint V W ι J H H₁) :
    LocalTruth V W ι J H H₁ (fun x => V.mem x A) ↔ Nearby W (ι J) (ι H) H₁ (ι A) := by
  constructor
  · rintro ⟨K,fk,m⟩
    refine ⟨ι K,⟨(pt.bc.sub _ _).mpr fk.1,pt.bc.finite fk.2⟩,?_⟩
    intro x mx e
    obtain ⟨u,mu,rfl⟩ := (pt.bc.members _ _).mp mx
    exact (pt.bc.mem _ _).mpr (m u mu e)
  rintro ⟨K,fk,m⟩
  obtain ⟨k,s,rfl⟩ := pt.bc.finite_sub fk.1 fk.2
  exact ⟨k,⟨s,pt.bc.reflect_finite fk.2⟩,fun _ h e =>
    (pt.bc.mem _ _).mp (m _ ((pt.bc.mem _ _).mpr h) e)⟩

end
end IU11121.Spectra.FreshRows
