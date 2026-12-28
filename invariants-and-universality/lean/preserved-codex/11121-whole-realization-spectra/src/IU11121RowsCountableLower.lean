import IU11121RowsAllPrefixes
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

def HasPrefixes (V : ZFCModel.{0}) (F i : V.obj) (G : Set V.obj) :=
  ∀ p, V.mem p F → ∀ u, Forcing.Prefix V.toSets p i u → u ∈ G

theorem lower_actions [Countable V.obj] (d : MeasuredIteration V Z J)
    (valid : ∀ p, V.mem p F → d.order.valid p) (ss : Supported V J s)
    (dom : ∀ p, V.mem p F → ∀ i, Dom V.toSets p i → Dom V.toSets s i)
    (bounds : NameBounds d s) (act : AllActions d s F) :
    ∀ p, V.mem p F → Forcing.Refines d.order s p := by
  have ok := prior_induction d s F (fun _ m h _ mp =>
    prefix_actions d valid ss dom bounds act m h mp)
  intro p mp
  exact refine_by_actions (valid _ mp) ss (dom _ mp) bounds
    (fun i mi _ _ pr _ _ => act _ mi _ pr (ok _ mi) _ mp)

theorem countable_lower [Countable V.obj] (d : MeasuredIteration V Z J)
    (sm : V.AtMost F V.omega) (valid : ∀ p, V.mem p F → d.order.valid p)
    (atStage : ∀ i, V.mem i J → (∃ p, V.mem p F ∧ Dom V.toSets p i) →
      ∀ G (g : Generic (d.stages i).forcing G), HasPrefixes V F i G →
        ∃ x, CommonAt d F i g x) :
    ∃ s, (∀ i, Dom V.toSets s i ↔ ∃ p, V.mem p F ∧ Dom V.toSets p i) ∧
      ∀ p, V.mem p F → Forcing.Refines d.order s p := by
  obtain ⟨s,ss,bd,dom,ev⟩ := common_map d sm valid
  refine ⟨s,dom,lower_actions d valid ss (fun _ mp i h => (dom i).mpr ⟨_,mp,h⟩) bd ?_⟩
  intro i mi u pu all p mp
  have localBound (m : Dom V.toSets s i) (G) (g : Generic (d.stages i).forcing G) (ug : u ∈ G) :
      CommonAt d F i g (g.name (V.app s i)) :=
    ev i m G g (atStage i mi ((dom _).mp m) G g
      fun q mq v pv => g.weaker u ug v (all q mq u v pu pv))
  constructor
  · exact fun m G g ug => (localBound m G g ug).1
  intro h G g ug
  have sp : Supported V J p := (valid p mp).1.1
  exact (localBound ((dom _).mpr ⟨p,mp,h⟩) G g ug).2 _ _ mp (sp.at h)

end
end IU11121.Spectra.FreshRows
