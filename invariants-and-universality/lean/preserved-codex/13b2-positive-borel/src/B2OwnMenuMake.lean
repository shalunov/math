import B2OwnMenuRow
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


variable {D₀ D₁ S₁ S₂ : V.obj}

structure letterMenu (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (c q Z₀ ρ K L j S₁ S₂ : V.obj) : Prop where
  first : startList V (V.app a.H δ) δ ρ K j q Z₀ S₁
  later : ∀ r u m, V.atPair S₂ (V.ordered r u) m ↔ V.mem r (V.app a.H δ) ∧
    V.mem u (C V) ∧ V.mem m (V.app a.H δ) ∧ childEntry V δ ρ a.H G.C c q Z₀ K L r u m
  shapes : ∀ z, V.mem z S₂ → ∃ r u m, z = V.ordered (V.ordered r u) m

theorem letterMenu.make (G : SharpEMDecoder V) (a : actualAlphabet V δ) (c q Z₀ ρ K L j : V.obj) :
    ∃ S₁ S₂, letterMenu G a c q Z₀ ρ K L j S₁ S₂ := by
  obtain ⟨S₁,e⟩ := startList.make V (V.app a.H δ) δ ρ K j q Z₀
  obtain ⟨A,r⟩ := V.cartesian (V.app a.H δ) (C V)
  obtain ⟨S₂,h⟩ := V.relate A (V.app a.H δ)
    (push V.omega (push δ (push ρ (push a.H (push G.C (push c (push q (push Z₀
      (push (sharpTag V 0) (push (sharpTag V 1) (push (sharpTag V 2) (push K (V.env L)))))))))))))
    (fun s => nextEntry V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)
      (s 10) (s 11) (s 12) (s 13) (s 14) (s 0) (s 1))
    (nextEntry.code V 5 6 7 8 9 10 11 12 13 14 15 16 17 0 1)
  change V.Rel A (V.app a.H δ) S₂ (nextEntry V V.omega δ ρ a.H G.C c q Z₀ (sharpTag V 0) (sharpTag V 1) (sharpTag V 2) K L) at h
  refine ⟨S₁,S₂,e,?_,?_⟩
  · intro x u m
    rw [←nextEntry.test a G]
    constructor
    · intro t
      obtain ⟨_,_,v,w,g⟩ := h.1 _ t
      obtain ⟨rfl,rfl⟩ := ordered_inj g
      obtain ⟨i,y⟩ := (product_entry r _ _).mp v
      exact ⟨i,y,w,(h.2 _ _ v w).mp t⟩
    rintro ⟨i,y,w,d⟩
    exact (h.2 _ _ ((product_entry r _ _).mpr ⟨i,y⟩) w).mpr d
  intro z t
  obtain ⟨_,m,v,_,rfl⟩ := h.1 _ t
  obtain ⟨x,u,_,_,rfl⟩ := (r _).mp v
  exact ⟨x,u,m,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
