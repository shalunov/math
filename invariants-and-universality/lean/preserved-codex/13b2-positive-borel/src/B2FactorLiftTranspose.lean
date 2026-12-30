import B2FactorLiftWords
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
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

theorem nameTranspose (u : codes V n X U) (s' : V.Map R n B)
    (m : ∀ i, V.mem i n → V.Map (V.app R i) D X) :
    ∃ g, V.Map g D U ∧ ∀ i, V.mem i n → fiberRow V X D g i (V.app R i) := by
  obtain ⟨S,d⟩ := V.relate D U (push n (V.env R))
    (fun s => ∀ i, V.mem i (s 2) → ∃ h y, V.atPair (s 3) i h ∧
      V.atPair h (s 0) y ∧ V.atPair (s 1) i y) (by sets16410)
  change V.Rel D U S (fun x f => ∀ i, V.mem i n → ∃ h y, V.atPair R i h ∧
    V.atPair h x y ∧ V.atPair f i y) at d
  obtain ⟨g,r,t⟩ := select d (by
    intro x z
    obtain ⟨Q,q⟩ := V.relate n X (push R (V.env x))
      (fun s => ∃ h, V.atPair (s 2) (s 0) h ∧ V.atPair h (s 3) (s 1)) (by sets16410)
    change V.Rel n X Q (fun i y => ∃ h, V.atPair R i h ∧ V.atPair h x y) at q
    obtain ⟨f,k,b⟩ := select q (fun _ e => ⟨_,((m _ e).2 _ z).1,_,(s'.2 _ e).2,((m _ e).2 _ z).2⟩)
    refine ⟨_,(u _).mpr k,?_⟩
    intro i e
    obtain ⟨y,h,v⟩ := b _ e
    exact ⟨_,_,h,v,(k.2 _ e).2⟩)
  refine ⟨_,r,fun _ z => ⟨m _ z,?_⟩⟩
  intro x v
  obtain ⟨h,y,b,e,l⟩ := t _ v _ z
  rw [← map_at s' b] at e
  exact (map_at (m _ z) e).trans (map_at ((u _).mp (r.2 _ v).1) l).symm

include c₀ in
theorem fiberModel.tuple (u : codes V n X U) (m : V.Map t₀ n T) (nw : V.mem n V.omega) :
    ∃ a D g, fiberIndex V I K f a D ∧ fiberTuple V n X T U p a D g t₀ := by
  obtain ⟨a,D,i,b,⟨z,y,v⟩,t⟩ := c₀.packAll m nw
  have q : fiberIndex V I K f a D := ⟨i,b,by rwa [map_at c₀.base.arrow.1 y]⟩
  obtain ⟨B,c⟩ := V.map_space D X
  obtain ⟨S,d⟩ := V.relate n B (push X (push p (push t₀ (push a (V.env D)))))
    (fun s => namesAt V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (by unfold namesAt; sets16410)
  change V.Rel n B S (fun i h => namesAt V X p t₀ a D i h) at d
  obtain ⟨R,r,l⟩ := select d (by
    intro j w
    obtain ⟨g,h⟩ := t _ w
    exact ⟨_,(c _).mpr h.1,h⟩)
  obtain ⟨g,e,h⟩ := nameTranspose u r (fun _ w => (l _ w).1)
  refine ⟨_,_,_,q,e,m,?_⟩
  intro j w
  obtain ⟨_,_,_,rfl,t,q⟩ := l _ w
  exact ⟨_,h _ w,(map_at c₀.map t).trans (map_at m q).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
