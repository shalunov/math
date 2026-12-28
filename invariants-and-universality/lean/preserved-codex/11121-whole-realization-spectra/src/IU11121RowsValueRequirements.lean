import IU11121RowsPointValues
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

def ValueRequirements (P : Presentation O) (K p τ n D : V.obj) :=
  ∀ w, V.mem w D ↔ ∃ y, V.mem y K ∧ Possible V P.carrier P.edges p τ n y w

theorem value_requirements (P : Presentation O) (K p τ : V.obj) :
    ∃ X, V.Map X V.omega (V.power P.carrier) ∧
      ∀ n, V.mem n V.omega → ValueRequirements P K p τ n (V.app X n) := by
  let e := push K (push P.carrier (push P.edges (push p (V.env τ))))
  obtain ⟨R,rr⟩ := V.relate V.omega (V.power P.carrier) e
    (fun z => ∀ w, V.mem w (z 1) ↔ ∃ y, V.mem y (z 2) ∧
      Possible V (z 3) (z 4) (z 5) (z 6) (z 0) y w)
    (by repeat' first | apply dPossible | apply D.iff | apply D.atom | apply D.every | apply D.some | apply D.both)
  obtain ⟨X,mx,h⟩ := select rr (by
    intro n mn
    obtain ⟨D,hD⟩ := V.cut P.carrier (push n e)
      (fun z => ∃ y, V.mem y (z 2) ∧ Possible V (z 3) (z 4) (z 5) (z 6) (z 1) y (z 0))
      (by apply D.some;apply D.both;apply D.atom;apply dPossible)
    refine ⟨D,(V.laws.power_spec _ _).mpr (fun w m => ((hD _).mp m).1),?_⟩
    intro w
    exact (hD w).trans ⟨And.right,fun t => ⟨t.choose_spec.2.1,t⟩⟩)
  exact ⟨X,mx,h⟩

theorem NamesMap.exact [Countable V.obj] (m : NamesMap P p τ K)
    (h : Possible V P.carrier P.edges p τ n x w)
    (h' : Possible V P.carrier P.edges p τ n y w) : x = y := by
  have wp := (P.edge _ _).mp h.2.choose_spec.2.1
  obtain ⟨G,g,gw⟩ := generate O wp.1
  have gp := g.weaker _ gw _ wp
  have f := m G g gp
  apply (ground_change P g).inject
  exact (map_at f ((possible_truth P g gp).mp ⟨_,gw,h⟩)).symm.trans
    (map_at f ((possible_truth P g gp).mp ⟨_,gw,h'⟩))

theorem NamesMap.requirements [Countable V.obj] (m : NamesMap P p τ K)
    (mn : V.mem n V.omega) (h : ValueRequirements P K p τ n D) : DenseBelow O p D := by
  constructor
  · intro w mw
    exact (P.edge w p).mp ((h w).mp mw).choose_spec.2.2.choose_spec.2.1
  intro q qp
  obtain ⟨w,wq,t⟩ := m.dense mn qp
  exact ⟨w,(h _).mpr t,wq⟩

end
end IU11121.Spectra.FreshRows
