import IU11121RowsLabelled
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

def Slalom (V : ZFCModel.{0}) (K S : V.obj) :=
  V.Map S V.omega (V.power K) ∧ ∀ n, V.mem n V.omega → FiniteSet V (V.app S n)

theorem Labelled.slalom (lab : Labelled P K p τ q B L) :
    ∃ S, Slalom V K S ∧ ∀ G (g : Generic O G), q ∈ G →
      ∀ n, V.mem n V.omega →
        ∃ y, V.mem y (V.app S n) ∧ (extension P g).app (g.name τ) (check P g n) = check P g y := by
  obtain ⟨_,ml⟩ := lab.codes
  obtain ⟨R,r⟩ := V.relate V.omega (V.power K) (V.env L)
    (fun z => ∃ l, V.atPair (z 2) (z 0) l ∧
      ∀ y, V.mem y (z 1) ↔ ∃ w, V.atPair l w y) (by sets16410)
  obtain ⟨S,ms,e⟩ := select r (by
    intro n mn
    obtain ⟨T,t⟩ := V.cut K (V.env (V.app L n)) (fun z => ∃ w, V.atPair (z 1) w (z 0))
      (by sets16410)
    refine ⟨T,(V.laws.power_spec _ _).mpr (fun _ h => ((t _).mp h).1),_,(ml.2 _ mn).2,?_⟩
    intro y
    refine (t _).trans ⟨And.right,?_⟩
    rintro ⟨w,h⟩
    exact ⟨(pair_domain (lab.runs n mn) h).2,_,h⟩)
  have image (n) (mn : V.mem n V.omega) (y) :
      V.mem y (V.app S n) ↔ ∃ w, V.atPair (V.app L n) w y := by
    obtain ⟨l,h,u⟩ := e n mn
    obtain rfl := map_at ml h
    exact u y
  refine ⟨S,⟨ms,?_⟩,?_⟩
  · intro n mn
    apply finite_of_bound _ (lab.read.finite n mn)
    apply image_small (lab.runs n mn) (V.refl_bound _)
    intro y my
    obtain ⟨w,h⟩ := (image n mn y).mp my
    exact ⟨_,(pair_domain (lab.runs n mn) h).1,map_at (lab.runs n mn) h⟩
  intro G g gq n mn
  obtain ⟨w,gw,mw⟩ := predense_hit P g gq (lab.read.pred _ mn)
  have gp := g.weaker _ gq _ lab.read.root
  exact ⟨_,(image n mn _).mpr ⟨_,((lab.runs n mn).2 _ mw).2⟩,
    map_at (lab.read.total _ g gp) ((possible_truth P g gp).mp ⟨w,gw,lab.labels _ mn _ mw⟩)⟩

theorem FiniteDecisions.slalom [Countable V.obj] (dec : FiniteDecisions P)
    (g₀ : Generic O G₀) {a : (extension P g₀).obj}
    (ma : (extension P g₀).Map a (extension P g₀).omega (check P g₀ K)) :
    ∃ S, Slalom V K S ∧ ∀ n, V.mem n V.omega →
      ∃ y, V.mem y (V.app S n) ∧ (extension P g₀).app a (check P g₀ n) = check P g₀ y := by
  obtain ⟨τ,rfl⟩ := as_name g₀ a
  obtain ⟨_,_,_,gq,rd⟩ := finite_reading P dec g₀ ma
  obtain ⟨_,lab⟩ := rd.labelled
  obtain ⟨S,h,v⟩ := lab.slalom
  exact ⟨S,h,v _ g₀ gq⟩

end
end IU11121.Spectra.FreshRows
