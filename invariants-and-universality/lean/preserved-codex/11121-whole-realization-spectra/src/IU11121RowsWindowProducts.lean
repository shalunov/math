import IU11121RowsWindowFamily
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

theorem shield2 {D0 D1 : V.obj} {P : V.obj → V.obj → V.obj → Prop}
    (sp : Space V J X) (m0 : V.AtMost D0 V.omega) (m1 : V.AtMost D1 V.omega)
    (q : ∀ S, Question V X S (fun u z => ∃ x0 x1, u = (V.ordered x0 x1) ∧ P x0 x1 z))
    (ev : ∀ x0, V.mem x0 D0 → ∀ x1, V.mem x1 D1 → IU11122.Observed V X b (P x0 x1)) :
    Shield V X J b (fun H => ∀ x0, V.mem x0 D0 → ∀ x1, V.mem x1 D1 → OnWindow V J H (P x0 x1)) := by
  obtain ⟨S0,s0,p0⟩ := small_box m0 m1
  have eq (x0 x1 z : V.obj) :
      (∃ y0 y1, (V.ordered x0 x1) = (V.ordered y0 y1) ∧ P y0 y1 z) ↔ P x0 x1 z := by
    refine ⟨?_,fun a => ⟨x0,x1,rfl,a⟩⟩
    rintro ⟨y0,y1,e0,a⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e0
    exact a
  refine ((q S0).shield sp s0 ?_).mono ?_
  · intro u0 h0
    obtain ⟨x0,x1,hx0,hx1,rfl⟩ := (p0 _).mp h0
    exact obs_congr (ev x0 hx0 x1 hx1) fun _ _ => (eq x0 x1 _).symm
  intro H _ w x0 hx0 x1 hx1
  exact (w _ ((p0 _).mpr ⟨_,_,hx0,hx1,rfl⟩)).congr fun _ _ => eq x0 x1 _

theorem shield3 {D0 D1 D2 : V.obj} {P : V.obj → V.obj → V.obj → V.obj → Prop}
    (sp : Space V J X) (m0 : V.AtMost D0 V.omega) (m1 : V.AtMost D1 V.omega) (m2 : V.AtMost D2 V.omega)
    (q : ∀ S, Question V X S (fun u z => ∃ x0 x1 x2, u = (V.ordered x0 (V.ordered x1 x2)) ∧ P x0 x1 x2 z))
    (ev : ∀ x0, V.mem x0 D0 → ∀ x1, V.mem x1 D1 → ∀ x2, V.mem x2 D2 → IU11122.Observed V X b (P x0 x1 x2)) :
    Shield V X J b (fun H => ∀ x0, V.mem x0 D0 → ∀ x1, V.mem x1 D1 → ∀ x2, V.mem x2 D2 → OnWindow V J H (P x0 x1 x2)) := by
  obtain ⟨S1,s1,p1⟩ := small_box m1 m2
  obtain ⟨S0,s0,p0⟩ := small_box m0 s1
  have eq (x0 x1 x2 z : V.obj) :
      (∃ y0 y1 y2, (V.ordered x0 (V.ordered x1 x2)) = (V.ordered y0 (V.ordered y1 y2)) ∧ P y0 y1 y2 z) ↔ P x0 x1 x2 z := by
    refine ⟨?_,fun a => ⟨x0,x1,x2,rfl,a⟩⟩
    rintro ⟨y0,y1,y2,e0,a⟩
    obtain ⟨rfl,e1⟩ := ordered_inj (M:=V) e0
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e1
    exact a
  refine ((q S0).shield sp s0 ?_).mono ?_
  · intro u0 h0
    obtain ⟨x0,u1,hx0,h1,rfl⟩ := (p0 _).mp h0
    obtain ⟨x1,x2,hx1,hx2,rfl⟩ := (p1 _).mp h1
    exact obs_congr (ev x0 hx0 x1 hx1 x2 hx2) fun _ _ => (eq x0 x1 x2 _).symm
  intro H _ w x0 hx0 x1 hx1 x2 hx2
  exact (w _ ((p0 _).mpr ⟨_,_,hx0,((p1 _).mpr ⟨_,_,hx1,hx2,rfl⟩),rfl⟩)).congr fun _ _ => eq x0 x1 x2 _

theorem shield4 {D0 D1 D2 D3 : V.obj} {P : V.obj → V.obj → V.obj → V.obj → V.obj → Prop}
    (sp : Space V J X) (m0 : V.AtMost D0 V.omega) (m1 : V.AtMost D1 V.omega) (m2 : V.AtMost D2 V.omega) (m3 : V.AtMost D3 V.omega)
    (q : ∀ S, Question V X S (fun u z => ∃ x0 x1 x2 x3, u = (V.ordered x0 (V.ordered x1 (V.ordered x2 x3))) ∧ P x0 x1 x2 x3 z))
    (ev : ∀ x0, V.mem x0 D0 → ∀ x1, V.mem x1 D1 → ∀ x2, V.mem x2 D2 → ∀ x3, V.mem x3 D3 → IU11122.Observed V X b (P x0 x1 x2 x3)) :
    Shield V X J b (fun H => ∀ x0, V.mem x0 D0 → ∀ x1, V.mem x1 D1 → ∀ x2, V.mem x2 D2 → ∀ x3, V.mem x3 D3 → OnWindow V J H (P x0 x1 x2 x3)) := by
  obtain ⟨S2,s2,p2⟩ := small_box m2 m3
  obtain ⟨S1,s1,p1⟩ := small_box m1 s2
  obtain ⟨S0,s0,p0⟩ := small_box m0 s1
  have eq (x0 x1 x2 x3 z : V.obj) :
      (∃ y0 y1 y2 y3, (V.ordered x0 (V.ordered x1 (V.ordered x2 x3))) = (V.ordered y0 (V.ordered y1 (V.ordered y2 y3))) ∧ P y0 y1 y2 y3 z) ↔ P x0 x1 x2 x3 z := by
    refine ⟨?_,fun a => ⟨x0,x1,x2,x3,rfl,a⟩⟩
    rintro ⟨y0,y1,y2,y3,e0,a⟩
    obtain ⟨rfl,e1⟩ := ordered_inj (M:=V) e0
    obtain ⟨rfl,e2⟩ := ordered_inj (M:=V) e1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e2
    exact a
  refine ((q S0).shield sp s0 ?_).mono ?_
  · intro u0 h0
    obtain ⟨x0,u1,hx0,h1,rfl⟩ := (p0 _).mp h0
    obtain ⟨x1,u2,hx1,h2,rfl⟩ := (p1 _).mp h1
    obtain ⟨x2,x3,hx2,hx3,rfl⟩ := (p2 _).mp h2
    exact obs_congr (ev x0 hx0 x1 hx1 x2 hx2 x3 hx3) fun _ _ => (eq x0 x1 x2 x3 _).symm
  intro H _ w x0 hx0 x1 hx1 x2 hx2 x3 hx3
  exact (w _ ((p0 _).mpr ⟨_,_,hx0,((p1 _).mpr ⟨_,_,hx1,((p2 _).mpr ⟨_,_,hx2,hx3,rfl⟩),rfl⟩),rfl⟩)).congr fun _ _ => eq x0 x1 x2 x3 _

end
end IU11121.Spectra.FreshRows
