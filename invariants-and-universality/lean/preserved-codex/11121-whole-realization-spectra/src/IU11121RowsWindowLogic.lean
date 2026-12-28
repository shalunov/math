import IU11121RowsForecastPost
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

def OnWindow (V : ZFCModel.{0}) (J H : V.obj) (P : V.obj → Prop) :=
  ∃ K, FiniteSubset V.toSets K J ∧ ∀ r t, V.mem r H → V.mem t H →
    SameBits V K r t → (P r ↔ P t)

theorem OnWindow.congr (a : OnWindow V J H P₀)
    (e : ∀ z, V.mem z H → (P₀ z ↔ Q₁ z)) : OnWindow V J H Q₁ := by
  obtain ⟨K,m,h⟩ := a
  exact ⟨K,m,fun _ _ x y t => (e _ x).symm.trans ((h _ _ x y t).trans (e _ y))⟩

theorem OnWindow.neg (a : OnWindow V J H P₀) :
    OnWindow V J H (fun x => ¬P₀ x) := by
  obtain ⟨K,m,h⟩ := a
  exact ⟨K,m,fun _ _ x y t => not_congr (h _ _ x y t)⟩

theorem OnWindow.and (a : OnWindow V J H P₀) (b : OnWindow V J H Q₁) :
    OnWindow V J H (fun x => P₀ x ∧ Q₁ x) := by
  obtain ⟨K,m,h⟩ := a
  obtain ⟨L,n,g⟩ := b
  obtain ⟨U,u,k,l⟩ := finite_join m n
  exact ⟨U,u,fun _ _ x y t => and_congr (h _ _ x y (fun _ z => t _ (k _ z)))
    (g _ _ x y (fun _ z => t _ (l _ z)))⟩

theorem OnWindow.clopen (a : OnWindow V J H (fun z => V.mem z A))
    (bits : ∀ z, V.mem z H → V.Map z J V.two) : ClopenOn V J H A := by
  obtain ⟨K,m,h⟩ := a
  refine ⟨K,m,?_⟩
  intro r t x y u
  refine h _ _ x y ?_
  intro i mi
  exact (map_at (bits t y) ((u _ _ mi).mp ((bits r x).2 _ (m.1 _ mi)).2)).symm

theorem OnWindow.decides (a : OnWindow V J H P₀) (pt : WindowPoint V W ι J H H₁) :
    LocalTruth V W ι J H H₁ P₀ ∨ LocalTruth V W ι J H H₁ (fun x => ¬P₀ x) := by
  obtain ⟨K,fk,ctrl⟩ := a
  obtain ⟨x,mx,e⟩ := pt.match_at fk
  have eq (y) (my : V.mem y H) (s : SameBits W (ι K) (ι y) H₁) :=
    ctrl _ _ mx my (pt.same fk.1 mx my e s)
  by_cases h : P₀ x
  · exact .inl ⟨K,fk,fun y my s => (eq y my s).mp h⟩
  exact .inr ⟨K,fk,fun y my s u => h ((eq y my s).mpr u)⟩

def ReadsAt (_pt : WindowPoint V W ι J H H₁) (P : V.obj → Prop) (q : Prop) :=
  OnWindow V J H P ∧ (LocalTruth V W ι J H H₁ P ↔ q)

theorem ReadsAt.congr (a : ReadsAt pt P₀ p₃)
    (e : ∀ z, V.mem z H → (P₀ z ↔ Q₁ z)) (h : p₃ ↔ q₃) : ReadsAt pt Q₁ q₃ :=
  ⟨a.1.congr e, Iff.trans ⟨fun k => k.mono fun _ m => (e _ m).mpr,
    fun k => k.mono fun _ m => (e _ m).mp⟩ (a.2.trans h)⟩

theorem ReadsAt.const (pt : WindowPoint V W ι J H H₁) (p : Prop) :
    ReadsAt pt (fun _ => p) p := by
  have fk := finite_zero V J
  refine ⟨⟨_,fk,fun _ _ _ _ _ => Iff.rfl⟩,?_,fun a => ⟨_,fk,fun _ _ _ => a⟩⟩
  intro h
  obtain ⟨_,_,k⟩ := h.get pt
  exact k

theorem ReadsAt.and (a : ReadsAt pt P₀ p₃) (b : ReadsAt pt Q₁ q₃) :
    ReadsAt pt (fun z => P₀ z ∧ Q₁ z) (p₃ ∧ q₃) :=
  ⟨a.1.and b.1,fun k => ⟨a.2.mp (k.mono fun _ _ m => m.1),b.2.mp (k.mono fun _ _ m => m.2)⟩,
    fun h => (a.2.mpr h.1).both (b.2.mpr h.2) pt.bc⟩

theorem ReadsAt.neg (a : ReadsAt pt P₀ p₃) : ReadsAt pt (fun z => ¬P₀ z) (¬p₃) :=
  ⟨a.1.neg,(pt.negative (a.1.decides pt)).trans (not_congr a.2)⟩

theorem ReadsAt.imp (a : ReadsAt pt P₀ p₃) (b : ReadsAt pt Q₁ q₃) :
    ReadsAt pt (fun z => P₀ z → Q₁ z) (p₃ → q₃) :=
  (a.and b.neg).neg.congr (fun _ _ => not_and.trans (imp_congr_right fun _ => not_not))
    (not_and.trans (imp_congr_right fun _ => not_not))

end
end IU11121.Spectra.FreshRows
