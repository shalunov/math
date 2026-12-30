import B2LocalEventData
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


variable {S₀ : returnData V} {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


structure ownedIndex (V : ZFCModel.{0}) (A : V.obj) (S : returnData V) (a D : V.obj) : Prop
    extends fiberIndex V S.I S.K S.f a D where
  dom : V.mem D A

include q₀ in
theorem ownedQuotient.allRows (u : V.mem a S₀.I) : ownedIndex V A S₀ a S₀.K :=
  ⟨⟨u,fun _ e => e,q₀.bridge.core.cover _ u⟩,q₀.bridge.core.domain⟩

include q₀ in
theorem ownedQuotient.emptyIndex : ownedIndex V A S₀ V.empty S₀.K :=
  q₀.allRows ((q₀.bridge.core.labels _).mpr ⟨⟨_,V.laws.infinity.1.1,
    LevyGraph.of_map (blankWord V w)⟩,fun _ _ _ z => (V.laws.empty_spec _ z).elim⟩)

include q₀ in
theorem ownedQuotient.rep (i : ownedIndex V A S₀ a D)
    (y : V.mem f X) (m : V.Map f D X) : V.mem (V.ordered f a) L := by
  obtain ⟨_,r,g⟩ := q₀.bridge.unary.total
  have d := (g.2 _ ((r _).mpr ⟨q₀.sub _ i.dom,i.sub⟩)).2
  obtain ⟨_,e,b⟩ := q₀.bridge.unary.read _ _ d
  rw [← map_at q₀.bridge.core.graph e] at b
  exact (q₀.reps.2 _ y _ i.label).mpr ⟨_,_,d,(b _ i.label).mpr i.hit,i.sub,m⟩

include q₀ in
theorem ownedQuotient.value (i : ownedIndex V A S₀ a D)
    (y : V.mem f X) (m : V.Map f D X) : V.mem (fiberValue V p f a) T :=
  (q₀.map.2 _ (q₀.rep i y m)).1

include q₀ in
theorem ownedQuotient.pull (y : V.mem x T) :
    ∃ a D g, ownedIndex V A S₀ a D ∧ V.mem g X ∧ V.Map g D X ∧ fiberValue V p g a = x := by
  obtain ⟨r,m,l⟩ := q₀.onto _ y
  obtain ⟨f,s',D,B,rfl,v,b,u,z,d,t⟩ := q₀.reps.entry m
  obtain ⟨_,e,g⟩ := q₀.bridge.unary.read _ _ u
  have q := (q₀.bridge.unary.inDomain u).1
  exact ⟨_,_,_,⟨⟨b,d,by rw [map_at q₀.bridge.core.graph e]; exact (g _ b).mp z⟩,
    q₀.bridge.unary.small _ q d⟩,v,t,l⟩

end IU13B2.Dyadic.InternalTree.Loom
