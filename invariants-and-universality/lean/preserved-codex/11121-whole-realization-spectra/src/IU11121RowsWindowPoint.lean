import IU11121RowsUniformWindow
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

structure WindowPoint (V W : ZFCModel.{0}) (ι : V.obj → W.obj) (J H : V.obj) (w : W.obj) : Prop where
  bc : BaseChange V W ι
  bits : ∀ x, V.mem x H → V.Map x J V.two
  value : W.Map w (ι J) W.two
  near : Adherent W (ι J) (ι H) w

def LocalTruth (V W : ZFCModel.{0}) (ι : V.obj → W.obj) (J H : V.obj)
    (w : W.obj) (P : V.obj → Prop) :=
  ∃ K, FiniteSubset V.toSets K J ∧ ∀ x, V.mem x H → SameBits W (ι K) (ι x) w → P x

theorem WindowPoint.match_at (pt : WindowPoint V W ι J H H₁)
    (fin : FiniteSubset V.toSets K J) :
    ∃ x, V.mem x H ∧ SameBits W (ι K) (ι x) H₁ := by
  obtain ⟨u,m,eq⟩ := pt.near (ι K) ⟨(pt.bc.sub _ _).mpr fin.1,pt.bc.finite fin.2⟩
  obtain ⟨x,mx,rfl⟩ := (pt.bc.members _ _).mp m
  exact ⟨x,mx,eq⟩

theorem WindowPoint.same (pt : WindowPoint V W ι J H H₁)
    (sub : V.sub K J) (mx : V.mem x H) (my : V.mem y H)
    (sx : SameBits W (ι K) (ι x) H₁) (sy : SameBits W (ι K) (ι y) H₁) :
    SameBits V K x y := by
  intro i mi
  have m := (pt.bc.mem _ _).mpr mi
  have e := (sx _ m).trans (sy _ m).symm
  rw [pt.bc.app (pt.bits _ mx) (sub _ mi),pt.bc.app (pt.bits _ my) (sub _ mi)] at e
  exact pt.bc.inject e

theorem LocalTruth.get (h : LocalTruth V W ι J H H₁ P₀) (pt : WindowPoint V W ι J H H₁) :
    ∃ x, V.mem x H ∧ P₀ x := by
  obtain ⟨_,fin,l⟩ := h
  obtain ⟨x,mx,k⟩ := pt.match_at fin
  exact ⟨x,mx,l _ mx k⟩

theorem LocalTruth.mono (h : LocalTruth V W ι J H H₁ P₀)
    (imp : ∀ x, V.mem x H → P₀ x → Q₁ x) : LocalTruth V W ι J H H₁ Q₁ := by
  obtain ⟨K,fk,t⟩ := h
  exact ⟨K,fk,fun x mx e => imp _ mx (t _ mx e)⟩

theorem LocalTruth.both (h : LocalTruth V W ι J H H₁ P₀)
    (t : LocalTruth V W ι J H H₁ Q₁) (bc : BaseChange V W ι) :
    LocalTruth V W ι J H H₁ (fun x => P₀ x ∧ Q₁ x) := by
  obtain ⟨A,fa,m⟩ := h
  obtain ⟨B,fb,n⟩ := t
  obtain ⟨U,u⟩ := union_set V A B
  have sa : V.sub A U := fun _ h => (u _).mpr (.inl h)
  have sb : V.sub B U := fun _ h => (u _).mpr (.inr h)
  refine ⟨U,⟨fun _ h => ((u _).mp h).elim (fa.1 _) (fb.1 _),finite_union fa.2 fb.2 u⟩,?_⟩
  exact fun x mx eq => ⟨m _ mx (fun i mi => eq i ((bc.sub _ _).mpr sa i mi)),
    n _ mx (fun i mi => eq i ((bc.sub _ _).mpr sb i mi))⟩

theorem WindowPoint.decides (pt : WindowPoint V W ι J H H₁) (cl : ClopenOn V J H A) :
    LocalTruth V W ι J H H₁ (fun x => V.mem x A) ∨
      LocalTruth V W ι J H H₁ (fun x => ¬V.mem x A) := by
  obtain ⟨Z,sp⟩ := V.map_space J V.two
  obtain ⟨K,fk,ctrl⟩ := cl.window sp (fun x m => (sp _).mpr (pt.bits _ m))
  obtain ⟨x,mx,e⟩ := pt.match_at fk
  have eq (y) (my : V.mem y H) (s : SameBits W (ι K) (ι y) H₁) :=
    ctrl _ _ mx my (pt.same fk.1 mx my e s)
  by_cases h : V.mem x A
  · exact .inl ⟨K,fk,fun y my s => (eq y my s).mp h⟩
  exact .inr ⟨K,fk,fun y my s u => h ((eq y my s).mpr u)⟩

end
end IU11121.Spectra.FreshRows
