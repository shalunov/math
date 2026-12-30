import B2OwnRoundFresh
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


variable {X₁ j₁ i₁ B' f₁ p₂ k₂ n₂ u₂ v₂ N₂ m₂ : V.obj}


/-- Exact information about a proposed letter that will be used in
    the transferred game. The lower tag is a single fixed ordered pair. -/
def writtenLetter (V : ZFCModel.{0}) (H C c q Z₀ δ ρ m μ N p k u v : V.obj) :=
  moveTag V m μ p k v N ∧ V.mem ρ μ ∧ V.mem μ δ ∧ V.atPair N q Z₀ ∧
  V.sub u k ∧ V.sub v k ∧
  (∀ b x, V.atPair N b x → V.mem b C ∧ V.Map x V.omega (V.app H μ)) ∧
  ∃ z, V.atPair N c z ∧ entryArgs V z k u v

theorem writtenLetter.proposal
    (w : writtenLetter V a₀.H G.C c q Z₀ δ ρ m μ N p k u v)
    (a : ampleCarrier V δ a₀.H D) (t : V.isTrans D)
    (nm : V.mem n V.omega) (sk : k = V.succ n) (md : V.mem m D) :
    proposedWord V D (readKit G) c m μ p k n u v N := by
  obtain ⟨tg,_,ml,_,uk,vk,rel,z,hit,ez⟩ := w
  unfold moveTag at tg
  subst m
  have split {x y} := @sharp_ambient_ordered_mem_fields V _ x y t
  have y := (split md).2
  have r := split y
  have x := (split r.1).2
  exact ⟨⟨_,y,_,r.1,_,x,rfl,rfl,rfl,rfl⟩,nm,sk,uk,vk,
    ⟨_,a.contains _ (column_level a.base ml),stageLevel.inLarger a.large a.base ml a.contains,rel⟩,
    z,(split (t _ r.2 _ hit)).2,hit,ez⟩

theorem freshRecord.written
    (r : freshRecord G a₀ d c X τ W A f k u v α μ N)
    (tag : moveTag V m μ p k v N) (rμ : V.mem ρ μ)
    (uk : V.sub u k) (vk : V.sub v k) (hit : V.atPair N q Z₀) :
    writtenLetter V a₀.H G.C c q Z₀ δ ρ m μ N p k u v := by
  obtain ⟨_,_,_,_,_,_,_,_,z,_,_,l,cl,_,_,args,e,_⟩ := r
  exact ⟨tag,rμ,l.1,hit,uk,vk,fun a b y => ⟨((cl a b).mp y).1,((cl a b).mp y).2.1⟩,z,e,args⟩

end IU13B2.Dyadic.InternalTree.Loom
