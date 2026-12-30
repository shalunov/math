import B2ChartCountable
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


theorem chartRowPush (h : chartEnum V L T E)
    (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (tx : V.mem T X) (d : V.app j T = T) (z : ∀ i, V.mem i T → V.app j i = i)
    (w : V.mem σ X) (u : V.atPair E i r)
    (domain : AttemptPrefixDomain V r n D) (v : AttemptAtomic V σ D Q)
    (l : ∀ x y, V.atPair σ x y → ∃ y', V.atPair j y y' ∧ V.atPair τ x y') :
    V.sub (V.app j σ) τ := by
  have m := v.1.map
  have g t (p : V.mem t σ) : ∃ i y, V.mem i T ∧ t = V.ordered i y := by
    obtain ⟨x,q,rfl⟩ := m.1 _ p
    obtain ⟨k,_,kx⟩ := (domain x).mp q
    rw [← map_at h.1.choose_spec u] at kx
    have s := h.2 _ (h.index _ _ u)
    exact ⟨x,_,s.1 _ (pair_domain s.2.1 kx).2,rfl⟩
  intro t p
  obtain ⟨x,y,r₁,rfl⟩ := chartGraphImage e a b w tx d z g
    (fun _ _ _ s v => (map_at m s).symm.trans (map_at m v)) _ p
  obtain ⟨u,r₂,r₃⟩ := l x y r₁
  rw [map_at e.1 r₂]
  exact r₃

theorem chartPathPush (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (wx : V.mem V.omega X) (px : V.mem p X) (nw : V.mem n V.omega)
    (m : V.Map p n V.omega) : V.app j p = p := by
  have h := actual_selected_omega_fixed e a b wx
  apply V.laws.ext
  intro x
  rw [seed_images e a b px wx nw m]
  constructor
  · rintro ⟨i,w,rfl⟩
    rw [h.2 _ (m.2 _ w).1]
    exact (m.2 _ w).2
  intro r
  obtain ⟨i,w,rfl⟩ := m.1 _ r
  exact ⟨_,w,by rw [h.2 _ (m.2 _ w).1]⟩


end IU13B2.Dyadic.InternalTree.Loom
