import RelayBeamEvaluated
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

variable {d : Cross.Stage V P L T D₀ X Y i}
variable {θ ζ : Formula} {Γ : V.obj}

theorem Fixtures.actual (h : Fixtures V Q L k S)
    (c : Cut V Q i X) (b : Cut V Q (V.succ i) Y)
    (w : Mounted d N₀ Y₀ U₀ S₀)
    (g : Generic (internalOrder d.it.orderOn) G)
    (p : sheetPool V i Y H)
    {H' : (d.world g).obj} (o : HighEnough (d.world g) H')
    (m : (d.world g).mem ((checkInclusion d.site (d.before g)).j H) H') :
    let e := checkInclusion d.site (d.before g)
    let E := d.world g
    readBench E H' E.omega E.empty (e.j i) (e.j X) (e.j Y) (e.j L) (e.j S) (e.j k)
      (filterObj d.site (d.before g)) (e.j H) := by
  intro e E
  let F := filterObj d.site (d.before g)
  have t := image_transitive e p.1
  have eq : localRead e F = (d.before g).name := funext (interpret_name d.site (d.before g))
  obtain ⟨_,r,_,_,ev⟩ := evaluation_in_hull o.algebra o.subsets o.images m t F
  have a (x) (u : V.mem x H) : E.mem ((d.before g).name x) H' := by
    rw [←eq]
    exact o.algebra.trans _ r _ (readAtEntry ev u).1
  obtain ⟨W⟩ := stock_exists E
  obtain ⟨_,_,_,tab,_⟩ := w.evaluated g W
  obtain ⟨j,z⟩ := h.supply c b w g tab p o a
  rw [←eq] at j z
  exact readBench.make o m (filter_mem d.site (d.before g)) p j z

end IU13B2.Dyadic.InternalTree.Loom
