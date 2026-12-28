import IU11121RowsMetSequence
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

def NamesMap (P : Presentation O) (p τ K : V.obj) :=
  ∀ G (g : Generic O G), p ∈ G →
    (extension P g).Map (g.name τ) (check P g V.omega) (check P g K)

theorem map_condition (P : Presentation O) (g₀ : Generic O G₀)
    (m : (extension P g₀).Map (g₀.name τ) (check P g₀ V.omega) (check P g₀ K)) :
    ∃ p ∈ G₀, NamesMap P p τ K := by
  obtain ⟨φ,c⟩ := UniversalCode.mapping 0 1 2
  obtain ⟨a,ha⟩ := labels_total V P.carrier V.omega
  obtain ⟨b,hb⟩ := labels_total V P.carrier K
  let s := push τ (push a (V.env b))
  rw [check_eq P g₀ ha,check_eq P g₀ hb] at m
  obtain ⟨p,pg,force⟩ := (g₀.truth s φ).mp ((c _ (normalized P g₀) (g₀.name ∘ s)).mpr m)
  refine ⟨p,pg,?_⟩
  intro G g gp
  rw [check_eq P g ha,check_eq P g hb]
  exact (c _ (normalized P g) (g.name ∘ s)).mp ((g.truth s φ).mpr ⟨_,gp,force⟩)

theorem Possible.stronger (P : Presentation O) (h : Possible V P.carrier P.edges p τ n y r)
    (qr : Forcing.Refines O q r) : Possible V P.carrier P.edges p τ n y q := by
  obtain ⟨_,z,e,l,a,c,s⟩ := h
  exact ⟨(P.valid _).mpr qr.1,z,e,(P.edge _ _).mpr (qr.trans ((P.edge _ _).mp l)),
    a,c,IU11122.propagate P s qr⟩

theorem NamesMap.dense [Countable V.obj] (m : NamesMap P p τ K)
    (mn : V.mem n V.omega) (qp : Forcing.Refines O q p) :
    ∃ w, Forcing.Refines O w q ∧ ∃ y, V.mem y K ∧ Possible V P.carrier P.edges p τ n y w := by
  obtain ⟨G,g,gq⟩ := generate O qp.1
  have gp := g.weaker _ gq _ qp
  obtain ⟨my,t⟩ := (m _ g gp).2 _ (((ground_change P g).mem _ _).mpr mn)
  obtain ⟨y,yk,eq⟩ := ((ground_change P g).members _ _).mp my
  rw [← eq] at t
  obtain ⟨r,gr,h⟩ := (possible_truth P g gp).mpr t
  obtain ⟨w,_,wr,wq⟩ := g.directed _ gr _ gq
  exact ⟨w,wq,y,yk,h.stronger P wr⟩

end
end IU11121.Spectra.FreshRows
