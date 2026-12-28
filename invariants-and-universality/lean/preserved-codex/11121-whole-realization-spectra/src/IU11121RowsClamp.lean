import IU11121RowsClosureMeasure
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

variable {Z' b' c' g' μ' : W.obj}

def Clamp (V : ZFCModel.{0}) (J H x y z : V.obj) :=
  ∀ i, V.mem i J → (V.mem i H → V.app z i = V.app x i) ∧
    (¬ V.mem i H → V.app z i = V.app y i)

theorem clampD (std : StandardApp V) (J H x y z : Nat) :
    V.D (fun a => Clamp V (a J) (a H) (a x) (a y) (a z)) := by
  unfold Clamp
  solveTree11121 std

theorem clamp (sp : Space V J Z) (mx : V.mem x Z) (my : V.mem y Z) (H : V.obj) :
    ∃ z, V.mem z Z ∧ Clamp V J H x y z := by
  obtain ⟨R,rr⟩ := V.relate J V.two (push H (push x (V.env y)))
    (fun z => (V.mem (z 0) (z 2) → V.atPair (z 3) (z 0) (z 1)) ∧
      (¬V.mem (z 0) (z 2) → V.atPair (z 4) (z 0) (z 1))) (by sets16410)
  have a := (sp _).mp mx
  have b := (sp _).mp my
  obtain ⟨z,mz,e⟩ := select rr (by
    intro i mi
    by_cases h : V.mem i H
    · exact ⟨_,(a.2 _ mi).1,fun _ => (a.2 _ mi).2,fun n => (n h).elim⟩
    exact ⟨_,(b.2 _ mi).1,fun n => (h n).elim,fun _ => (b.2 _ mi).2⟩)
  exact ⟨_,(sp _).mpr mz,fun i mi =>
    ⟨fun h => (map_at a ((e i mi).1 h)).symm, fun h => (map_at b ((e i mi).2 h)).symm⟩⟩

theorem Clamp.unique (c₁ : Clamp V J H x y z) (c₂ : Clamp V J H x y w)
    (sp : Space V J Z) (mz : V.mem z Z) (mw : V.mem w Z) : z = w := by
  apply V.map_ext ((sp _).mp mz) ((sp _).mp mw)
  intro i mi
  by_cases h : V.mem i H
  · exact ((c₁ i mi).1 h).trans ((c₂ i mi).1 h).symm
  exact ((c₁ i mi).2 h).trans ((c₂ i mi).2 h).symm

def Frozen (V : ZFCModel.{0}) (J Z H x A B : V.obj) :=
  ∀ y, V.mem y B ↔ V.mem y Z ∧ ∃ z, V.mem z A ∧ Clamp V J H x y z

theorem frozen (std : StandardApp V) (J Z H x A : V.obj) :
    ∃ B, Frozen V J Z H x A B :=
  V.cut Z (push J (push H (push x (V.env A))))
    (fun t => ∃ z, V.mem z (t 4) ∧ Clamp V (t 1) (t 2) (t 3) (t 0) z)
    (by repeat' first | apply clampD std | apply D.atom | apply D.both | apply D.some)

theorem Frozen.read (fr : Frozen V J Z H x A B) (sp : Space V J Z)
    (sub : V.sub A Z) (my : V.mem y Z) (mz : V.mem z Z) (cl : Clamp V J H x y z) :
    V.mem y B ↔ V.mem z A := by
  constructor
  · intro m
    obtain ⟨_,u,mu,d⟩ := (fr _).mp m
    exact (d.unique cl sp (sub _ mu) mz) ▸ mu
  exact fun m => (fr _).mpr ⟨my,z,m,cl⟩

theorem Frozen.mono (fr : Frozen V J Z H x A B) (gs : Frozen V J Z H x C D)
    (sub : V.sub A C) : V.sub B D := by
  intro y my
  obtain ⟨m,z,mz,d⟩ := (fr _).mp my
  exact (gs _).mpr ⟨m,z,sub _ mz,d⟩

end
end IU11121.Spectra.FreshRows
