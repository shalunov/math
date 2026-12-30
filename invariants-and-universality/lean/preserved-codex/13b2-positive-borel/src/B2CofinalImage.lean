import B2CofinalSpan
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

include c₀ in
theorem fiberModel.image (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (h : V.mem A X) (span : NominalSpan V A B f I)
    (d : fiberConstants V X T K p j) : B = V.app j A := by
  have sub := c₀.ambient _ h
  apply V.laws.ext
  intro x
  constructor
  · intro w
    obtain ⟨g,a,m,t⟩ := c₀.names l sub span w
    obtain ⟨o,D,i,n⟩ := c₀.testInput l sub m
    obtain ⟨g',k,e⟩ := IU1796.History.constant_graph D h
    rw [← c₀.testValue l inc sub span m t,← c₀.constantCompare d i k h e]
    obtain ⟨g₁,a',D',Y,u,_,_,_,_,_,v⟩ := l.classes.entry m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) u
    refine (c₀.memHit i n k).mpr ⟨_,fun _ z => z,i.hit,fun y y' => iff_of_true y' ?_⟩
    dsimp only
    rw [e _ y']
    exact (v.2 _ (pair_domain v (n.2 _ y').2).1).1
  intro w
  obtain ⟨a,D,g,i,n,rfl⟩ := c₀.pull (c₀.target _ (d.1.2 _ h).1 _ w)
  obtain ⟨g',k,e⟩ := IU1796.History.constant_graph D h
  rw [← c₀.constantCompare d i k h e] at w
  obtain ⟨R,u,t,o⟩ := (c₀.memHit i n k).mp w
  obtain ⟨g₁,m,r⟩ := chartRestrict n u (fun _ z => z)
  have z : V.Map g₁ R A := by
    refine ⟨m.1,fun y b => ⟨?_,(m.2 _ b).2⟩⟩
    rw [r _ b,← e _ (u _ b)]
    exact (o _ (u _ b)).mp b
  have i' : fiberIndex V I K f a R := ⟨i.label,fun _ b => i.sub _ (u _ b),t⟩
  have y : V.mem g₁ A := by
    rw [c₀.first] at z ⊢
    exact returnClosed.rank c₀.low c₀.col (c₀.first ▸ c₀.base.small) (V.pair R g₁)
      _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) i'.sub _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) z
  have l' := c₀.lowPair l i' z y
  rw [← c₀.restrict i n m u t r]
  rw [fiberValue,c₀.agree l inc sub d l']
  exact (l.map.2 _ l').1


end IU13B2.Dyadic.InternalTree.Loom
