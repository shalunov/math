import B2EarlierSelected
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


/-- Closure required of the earlier rank on the actual domain, stated
    inside the larger carrier in which the comparison is constructed. -/
def returnClosed (V : ZFCModel.{0}) (X A K : V.obj) :=
  ∀ D, V.mem D X → V.sub D K → ∀ f, V.mem f X → V.Map f D A → V.mem f A

theorem returnClosed.ticket (V : ZFCModel.{0}) (a k : Nat) :
    relativeTicket V (fun X s => returnClosed V X (s a) (s k)) := by
  unfold returnClosed
  repeat' first | apply relativeTicket.each | apply relativeTicket.imp |
    apply relativeTicket.map | apply relativeTicket.mem | apply relativeTicket.sub

theorem returnClosed.rank (h : Inaccessible V η) (v : levels V η W)
    (u : V.mem K (V.app W η)) (X : V.obj) : returnClosed V X (V.app W η) K := by
  intro D _ d f _ m
  have p := rank_subset_mem v u d
  obtain ⟨C,y,g⟩ := rank_image_closed h v p m
  exact rank_map_mem h v p y (f:=f) ⟨m.1,fun _ w =>
    ⟨(g _).mpr ⟨_,w,(m.2 _ w).2⟩,(m.2 _ w).2⟩⟩

theorem returnClosed.contains (u : returnClosed V X A K)
    (h : Inaccessible V η) (v : levels V η W) (x : X = V.app W η)
    (a : V.mem A X) (k : V.mem K X) (d : V.sub D K) (m : V.Map f D A) : V.mem f A := by
  subst X
  have p := rank_subset_mem v k d
  exact u _ p d _ (rank_map_mem h v p a m) m

theorem returnClosed.seed (u : returnClosed V X A K)
    (h : Inaccessible V η) (v : levels V η W) (x : X = V.app W η)
    (a : V.mem A X) (t : V.isTrans A) (k : V.mem K A)
    (l : ∀ s, V.mem s K ↔ ∃ n, V.mem n V.omega ∧ V.Map s n κ) :
    seedClosed V κ A := by
  have kx : V.mem K X := (x.symm ▸ v.trans h.1.1 (at_top _ _) : V.isTrans X) _ a _ k
  intro n D nw p
  have b : V.sub D K := fun _ z => (l _).mpr ⟨n,nw,(p _).mp z⟩
  exact ⟨fun _ z => t _ k _ (b _ z), fun _ m => u.contains h v x a kx b m⟩

end IU13B2.Dyadic.InternalTree.Loom
