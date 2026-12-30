import B2CompactDecode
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


theorem stepColumnPower (v : levels V θ H) (o : V.Ordinal θ)
    (d : V.mem (V.succ β) (V.succ θ)) :
    V.app H (V.succ β) = V.power (V.app H β) := by
  apply V.laws.ext
  intro x
  rw [v.2 _ d,V.laws.power_spec]
  refine ⟨?_,fun s => ⟨β,at_top _ _,s⟩⟩
  rintro ⟨b,m,s⟩
  rcases (V.mem_succ _ _).mp m with h|rfl
  · have k := (ordinal_succ_native o).1 _ d _ (at_top _ _)
    exact fun _ z => v.mono o k h _ (s _ z)
  exact s

theorem threeColumnPower (v : levels V (plusThree V β) H) (o : V.Ordinal β) :
    V.app H (plusThree V β) = V.power (V.power (V.power (V.app H β))) ∧
    V.app H (V.succ β) = V.power (V.app H β) := by
  have h := plusThree.ordinal o
  have d : V.mem (V.succ (V.succ β)) (V.succ (plusThree V β)) := below_top (at_top _ _)
  have s := stepColumnPower v h (β:=β) (below_top (below_top (at_top _ _)))
  refine ⟨?_,s⟩
  rw [show plusThree V β = V.succ (V.succ (V.succ β)) from rfl,
    stepColumnPower v h (at_top _ _),stepColumnPower v h d,s]

def twoDown (V : ZFCModel.{0}) (B U : V.obj) :=
  (∀ x, V.mem x U → ∃ y, V.mem y B ∧ ∃ z, V.mem z y ∧ V.mem x z) ∧
  ∀ y, V.mem y B → ∀ z, V.mem z y → ∀ x, V.mem x z → V.mem x U

theorem twoDown.power (V : ZFCModel.{0}) (U : V.obj) : twoDown V (V.power (V.power U)) U := by
  have m (x) : V.mem x (V.power x) := (V.laws.power_spec _ _).mpr fun _ a => a
  exact ⟨fun _ z => ⟨_,m _,_,m _,z⟩,fun _ y _ w _ t =>
    (V.laws.power_spec _ _).mp ((V.laws.power_spec _ _).mp y _ w) _ t⟩

theorem twoDown.unique (h : twoDown V B U) (g : twoDown V B T) : U = T := by
  have sub {U T} (a : twoDown V B U) (b : twoDown V B T) : V.sub U T := by
    intro x y
    obtain ⟨_,l,_,m,t⟩ := a.1 _ y
    exact b.2 _ l _ m _ t
  exact V.laws.ext _ _ fun _ => ⟨sub h g _,sub g h _⟩

theorem twoDown.ticket (V : ZFCModel.{0}) (U : Nat) :
    relativeTicket V (fun B s => twoDown V B (s U)) := by
  unfold twoDown
  repeat' first | apply relativeTicket.both | apply relativeTicket.mem | apply relativeTicket.hit |
    apply relativeTicket.inside | apply relativeTicket.some | apply relativeTicket.each

end IU13B2.Dyadic.InternalTree.Loom
