import B2RegularPreparedGame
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


open Fragment
variable {S₁ C g₀ : V.obj}

theorem wideStep (h : Rule V H f) (sub : V.sub A H) (q : V.InfiniteCard k)
    (c : V.AtMost A k) : ∃ B, V.sub B H ∧ V.AtMost B k ∧ Fragment.Step V H f A B := by
  obtain ⟨T,t⟩ := V.cartesian A A
  obtain ⟨Z,z⟩ := V.cartesian k k
  have p := ZFCModel.trans (product_bound t z c c) (V.square q z)
  obtain ⟨U,u⟩ := V.cut H (push T (V.env f))
    (fun e => ∃ w, V.mem w (e 1) ∧ V.atPair (e 2) w (e 0)) (by int16410)
  change ∀ z, V.mem z U ↔ V.mem z H ∧ ∃ w, V.mem w T ∧ V.atPair f w z at u
  have count : V.AtMost U k := by
    refine cover_bound (r := f) q p (fun _ n => ((u _).mp n).2) ?_
    intro i hi X b
    obtain ⟨x,y,hx,hy,rfl⟩ := (t _).mp hi
    refine ZFCModel.trans (h _ _ (sub _ hx) (sub _ hy) X ?_) (sub_bound (infinite_sub q))
    intro z
    rw [b]
    exact ⟨fun ⟨l,r⟩ => ⟨((u _).mp l).1,r⟩,fun ⟨l,r⟩ => ⟨(u _).mpr ⟨l,_,hi,r⟩,r⟩⟩
  refine ⟨_,?_,Fragment.union_bound q c count,fun _ n => (union_iff _ _ _ _).mpr (.inl n),?_⟩
  · intro z hz
    exact ((union_iff _ _ _ _).mp hz).elim (sub _) (fun a => ((u _).mp a).1)
  · intro x y z hx hy hz l
    exact (union_iff _ _ _ _).mpr (.inr ((u _).mpr
      ⟨hz,_,(t _).mpr ⟨_,_,hx,hy,rfl⟩,l⟩))


end IU13B2.Dyadic.InternalTree.Loom
