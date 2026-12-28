import RelayLightSignal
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

theorem Fixtures.slot (h : Fixtures V Q L k S)
    (b : V.mem p Q) (t : V.mem y Q) (m : V.mem i V.omegaTwo) (n₀ : V.mem n V.omega)
    (z : Wire V S i n p y) : ∃ u, V.atPair p i u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,f,g,v⟩ := h.charts
  obtain ⟨_,_,rfl,rfl,z₀⟩ := z
  obtain ⟨_,_,_,_,_,_,a₀,a₁,a₂,_⟩ := (v.2 _ _ ((product_entry f _ _).mpr ⟨m,n₀⟩)
    ((product_entry g _ _).mpr ⟨b,t⟩)).mp z₀
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) a₀
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) a₁
  exact ⟨_,a₂⟩

theorem along_fiber (g : Generic (internalOrder d.it.orderOn) G)
    {W : Stock (d.world g)} {F : Set (d.world g).obj}
    (h : DyadicTables T D₀ i d.site (d.before g) W) (t : Generic (tripleOrder W) F)
    (a : p ∈ alongClosure d g F) (u₀ : V.atPair p i u) :
    Fiber V i Y (segment V G X) p u ∧ (d.before g).name u ∈ F := by
  obtain ⟨q,z⟩ := prefix_exists V p i
  have s := ((d.right _).mp a.1).1
  obtain ⟨q₀,q₁,_⟩ := d.it.projections.restrict _ d.here _ _ s z
  have x := (d.left _).mpr ⟨q₀,prefix_early z⟩
  have y := cut_inside d.left d.right (fun _ b => (V.mem_succ _ _).mpr (.inl b)) _ x
  have v := (along_generic h t).weaker _ a _ ⟨a.1,y,q₁⟩
  have r : q ∈ segment V G X := (along_segment h t) ▸ (show q ∈ segment V (alongClosure d g F) X from ⟨v,x⟩)
  have w : Fiber V i Y (segment V G X) p u := ⟨a.1,u₀,q,r,z⟩
  exact ⟨w,(along_slots h t _).mpr ⟨_,a,_,u₀,self (h.names _ (permit d w))⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
