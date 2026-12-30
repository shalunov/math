import B2FiberInterpret
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

theorem fiberHolds.graph (r : V.Rel (V.power U) (V.power U') R (fiberHolds V n X T U I K f p)) :
    V.atPair R Y Y' ↔ V.sub Y U ∧ V.sub Y' U' ∧ fiberHolds V n X T U I K f p Y Y' := by
  constructor
  · intro t
    obtain ⟨_,_,a,b,e⟩ := r.1 _ t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    exact ⟨(V.laws.power_spec _ _).mp a,(V.laws.power_spec _ _).mp b,(r.2 _ _ a b).mp t⟩
  exact fun ⟨a,b,w⟩ => (r.2 _ _ ((V.laws.power_spec _ _).mpr a)
    ((V.laws.power_spec _ _).mpr b)).mpr w

include c₀ in
theorem fiberModel.closed (u : codes V n X U) (v : codes V n T U')
    (r : V.Rel (V.power U) (V.power U') R (fiberHolds V n X T U I K f p)) :
    IU13B1.Large.Closed V n X T U U' R := by
  constructor
  · intro i j iw jw D E' k
    refine (fiberHolds.graph r).mpr ⟨?_,?_,c₀.atoms v iw jw k⟩
    · rcases k with ⟨a,_⟩|⟨a,_⟩ <;> exact fun _ m => ((a _).mp m).1
    rcases k with ⟨_,a⟩|⟨_,a⟩ <;> exact fun _ m => ((a _).mp m).1
  · intro D E' z P Q l t
    exact (fiberHolds.graph r).mpr ⟨fun _ b => ((l _).mp b).1,fun _ b => ((t _).mp b).1,
      c₀.neg v ((fiberHolds.graph r).mp z).2.2 l t⟩
  · intro D E' P Q z w L R' a b
    obtain ⟨k,d,h⟩ := (fiberHolds.graph r).mp z
    exact (fiberHolds.graph r).mpr ⟨fun _ l => k _ ((a _).mp l).1,fun _ l => d _ ((b _).mp l).1,
      c₀.conjunction h ((fiberHolds.graph r).mp w).2.2 a b⟩
  intro i iw D E' z P Q l t
  refine (fiberHolds.graph r).mpr ⟨?_,?_,c₀.existential u iw ((fiberHolds.graph r).mp z).2.2 l t⟩
  · intro x m
    obtain ⟨_,_,w⟩ := (l _).mp m
    exact (u _).mpr w.1
  intro x m
  obtain ⟨_,_,w⟩ := (t _).mp m
  exact (v _).mpr w.1


end IU13B2.Dyadic.InternalTree.Loom
