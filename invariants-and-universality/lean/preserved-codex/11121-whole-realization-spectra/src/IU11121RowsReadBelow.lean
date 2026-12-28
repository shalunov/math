import IU11121RowsInternalLabels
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

def ReadBelow (d : MeasuredIteration V Z J) (G : Set V.obj)
    (gen : Generic d.order G) (K : V.obj) (a : (extension d.presentation gen).obj) (i : V.obj) :=
  ∀ (P : Presentation (d.stages i).forcing)
    (g : Generic (d.stages i).forcing (PrefixFilter d G i))
    (j : (extension P g).obj → (extension d.presentation gen).obj),
    BaseChange (extension P g) (extension d.presentation gen) j →
    (∀ x, j (check P g x) = check d.presentation gen x) →
      ∃ u, (extension P g).Map u (extension P g).omega (check P g K) ∧ j u = a

theorem Labelled.prefix [Countable V.obj] {d : MeasuredIteration V Z J}
    (lab : Labelled d.presentation K p τ q B L)
    (gen : Generic d.order G₀) (gq : q ∈ G₀) (mi : V.mem i J)
    (support : ∀ n, V.mem n V.omega → ∀ w, V.mem w (V.app B n) →
      ∀ j, Dom V.toSets w j → V.mem j i) :
    ReadBelow d G₀ gen K (gen.name τ) i := by
  intro P g j bj fix
  obtain ⟨H,filt⟩ := filter_inside P g
  have bc := ground_change P g
  obtain ⟨u,mu,ev⟩ := lab.inside gen gq bc (H₁:=H) (by
    intro n mn w mw
    rw [filt.read bc]
    exact prefix_equiv gen mi ((d.presentation.valid _).mp
      ((V.laws.power_spec _ _).mp (lab.read.rows.2 _ mn).1 w mw)) (support _ mn w mw))
  refine ⟨u,by rwa [← bc.omega],?_⟩
  have m := bj.map mu
  rw [fix,fix] at m
  have mv := lab.read.total _ gen (gen.weaker _ gq _ lab.read.root)
  apply (extension d.presentation gen).map_ext m mv
  intro t mt
  obtain ⟨n,mn,rfl⟩ := ((ground_change d.presentation gen).members _ _).mp mt
  obtain ⟨y,eu,ea⟩ := ev n mn
  rw [ea,← fix n,bj.app mu ((bc.mem _ _).mpr mn),eu,fix]

theorem read_bounded [Countable V.obj] {d : MeasuredIteration V Z J}
    (dec : FiniteDecisions d.presentation) (gen : Generic d.order G₀)
    {a : (extension d.presentation gen).obj}
    (ma : (extension d.presentation gen).Map a (extension d.presentation gen).omega
      (check d.presentation gen K)) :
    ∃ S, V.sub S J ∧ V.AtMost S V.omega ∧
      ∀ i, V.mem i J → V.sub S i → ReadBelow d G₀ gen K a i := by
  obtain ⟨τ,rfl⟩ := as_name gen a
  obtain ⟨_,_,_,gq,rd⟩ := finite_reading _ dec gen ma
  obtain ⟨S,sub,sm,all⟩ := support_of_reading (d:=d) rd
  obtain ⟨_,lab⟩ := rd.labelled
  exact ⟨S,sub,sm,fun _ mi si => lab.prefix gen gq mi
    (fun n mn w mw j h => si _ (all n mn w mw j h))⟩

end
end IU11121.Spectra.FreshRows
