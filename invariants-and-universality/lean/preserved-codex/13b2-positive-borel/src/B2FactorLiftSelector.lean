import B2FactorLiftLow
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


variable {g₀ g₁ g₂ C C' P' p' h₀ h₁ N₁ N₂ E₀ F₀ S₀ : V.obj}
variable (y₀ : pairedLift V η H σ H' A B X T f I K Z P E F W p ℓ e N₁ N₂ T' W' p' ℓ')

def entryPick (V : ZFCModel.{0}) (T I W p R : V.obj) :=
  V.Map R T I ∧ ∀ x, V.mem x T → ∃ g, V.mem (V.ordered g (V.app R x)) W ∧
    V.atPair p (V.ordered g (V.app R x)) x

theorem subtreeQuotient.pick (d : subtreeQuotient V X T i I K E F W p) :
    ∃ R, entryPick V T I W p R := by
  obtain ⟨D,z⟩ := V.relate T I (push W (V.env p))
    (fun s => ∃ g w, w = V.ordered g (s 1) ∧ V.mem w (s 2) ∧ V.atPair (s 3) w (s 0))
    (by sets16410)
  change V.Rel T I D (fun x a => ∃ g w, w = V.ordered g a ∧ V.mem w W ∧ V.atPair p w x) at z
  obtain ⟨R,k,l⟩ := select z (by
    intro x t
    obtain ⟨y,m,rfl⟩ := d.onto _ t
    obtain ⟨g,a,rfl,_,w⟩ := d.classes.1 _ m
    exact ⟨_,w,g,_,rfl,m,(d.map.2 _ m).2⟩)
  refine ⟨_,k,?_⟩
  intro x t
  obtain ⟨g,_,rfl,a,b⟩ := l _ t
  exact ⟨g,a,b⟩

include y₀ in
theorem pairedLift.reflectIndex (l : V.mem a I) (s' : V.sub D K)
    (t : V.mem (V.app e a) (V.app (V.app e f) D)) : fiberIndex V I K f a D := by
  have q := y₀.side
  have r := y₀.near.lowSubset s'
  rw [q.eval y₀.graph y₀.near.base.arrow.1 y₀.far.base.arrow.1 r] at t
  exact ⟨l,s',(q.arrow.mem_iff (q.source _ y₀.names _ l)
    (q.source _ y₀.carrier _ (y₀.near.base.arrow.1.2 _ r).1)).mp t⟩

include y₀ in
theorem pairedLift.liftValue (h : liftedValues V X T T' I K f p e p' j)
    (d : entryPick V T' (V.app e I) W' p' R) (x₁ : V.mem x T')
    (z : V.mem a N₁) (v : V.app e a = V.app R x) :
    ∃ y, V.mem y T ∧ V.app j y = x := by
  obtain ⟨g,w,t⟩ := d.2 _ x₁
  rw [← v] at w t
  obtain ⟨g₀,b,D,Y,b₁,_,u,l,r,s',m⟩ := y₀.far.reps.entry w
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) b₁
  obtain ⟨_,b₂,b₃⟩ := y₀.far.base.first _ _ l
  have p₀ : V.mem (V.app e a) (V.app (V.app e f) D) := by
    rw [map_at y₀.far.base.arrow.1 b₂]
    exact (b₃ _ u).mp r
  have i := y₀.reflectIndex ((y₀.side.arrow.mem_iff z y₀.names).mp u) s' p₀
  exact ⟨_,y₀.near.value i m,(h.2.2 _ _ _ i m).trans (map_at y₀.far.map t)⟩

end IU13B2.Dyadic.InternalTree.Loom
