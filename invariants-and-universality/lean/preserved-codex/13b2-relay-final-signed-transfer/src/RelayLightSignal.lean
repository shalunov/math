import RelayLightChart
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

theorem Fixtures.read (h : Fixtures V Q L k S)
    (c : Cut V Q i X) (b : Cut V Q (V.succ i) Y)
    (w : Mounted d N₀ Y₀ U₀ S₀) : readSignal d k S := by
  obtain ⟨φ',θ',ζ',π',Γ',co,u,v,r,⟨_,m,t⟩,a⟩ := h.charts
  obtain ⟨_,D,U,F,N,j,q,s,z,l⟩ := t _ d.here
  obtain rfl := cut_unique c q
  let M : Presentation (internalOrder (cut_order d.it.orderOn d.left)) :=
    ⟨X,D,fun _ => Iff.rfl,fun _ _ => s _ _⟩
  have sheet := from_certificate M d.site co u z l
  intro G g e p x i' n n₀
  obtain ⟨y,y₀,pr⟩ := i'.2.2
  have i₀ := ((d.right _).mp i'.1).1
  have z₀ := g.weaker _ y₀.1 _ ⟨g.valid _ y₀.1,blank d.it,at_blank d.it (g.valid _ y₀.1)⟩
  obtain ⟨W⟩ := stock_exists (d.world g)
  obtain ⟨_,_,b₁,h₁,t₁⟩ := at_prefix_entry d w g sheet W v z₀ i₀ pr y₀.1 i'.2.1
  have dec : Decoded V e (segment V G X) ζ' Γ' i x b₁ := by
    refine ⟨h₁.1,fun m₀ a₀ => (h₁.2 _ a₀).trans ?_⟩
    apply exists_congr
    intro z'
    apply and_congr_right
    intro j₀
    exact (signal_change d.site M _ _ j₀.2).trans (yes_iff m d.here j).symm
  rw [positive_bit t₁ ((digit e _).mpr ⟨_,n₀,rfl⟩),reported r dec]
  have show₀ (z') (u₀ : z' ∈ segment V G X) := a.shows d.here n₀ ((b _).mp i'.1).1
    ((c _).mp u₀.2).1 i'.2.1 (fun _ f => Rise.functional d i'.1 f i'.2.1)
  exact ⟨fun ⟨_,_,k₁,k₂,k₃,k₄⟩ => ⟨_,k₃,(show₀ _ k₃).mpr ⟨_,k₁,k₂,k₄⟩⟩,
    fun ⟨_,u₁,u₂⟩ => by
      obtain ⟨_,k₁,k₂,k₃⟩ := (show₀ _ u₁).mp u₂
      exact ⟨_,_,k₁,k₂,u₁,k₃⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
