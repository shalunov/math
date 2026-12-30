import B2WideFold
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


theorem wideRank (w : V.mem κ θ) (h : V.Cofinality θ θ)
    (v : levels V θ H) : ∀ b, V.AtMost b κ → V.sub b (V.app H θ) → V.mem b (V.app H θ) := by
  have o := h.1.1
  intro b c s
  apply (v.2 θ (at_top _ _) b).mpr
  by_cases u : ∃ x, V.mem x b
  · obtain ⟨D,d⟩ := V.relate b θ (V.env H)
      (fun s => ∃ X, V.atPair (s 2) (s 1) X ∧ V.sub (s 0) X) (by sets16410)
    change V.Rel b θ D (fun x i => ∃ X, V.atPair H i X ∧ V.sub x X) at d
    have hm := v.1.choose_spec
    obtain ⟨f,m,t⟩ := select d (by
      intro x z
      obtain ⟨i,r,l⟩ := (v.2 θ (at_top _ _) x).mp (s x z)
      exact ⟨i,r,_,(hm.2 _ (below_top r)).2,l⟩)
    obtain ⟨p,k,a⟩ := V.onto_of_small c u
    obtain ⟨g,j,l⟩ := actual_seed_pull_function k m
    have bound : ∃ y, V.mem y θ ∧ ∀ i, V.mem i κ → V.mem (V.app g i) y := by
      by_contra no
      apply h.2.2 κ w
      refine ⟨g,j,?_⟩
      intro x r
      by_contra notHit
      apply no
      refine ⟨x,r,?_⟩
      intro i iw
      rcases o.2.2 _ _ r (j.2 _ iw).1 with e|e|e
      · exact (notHit ⟨i,iw,.inl e⟩).elim
      · exact (notHit ⟨i,iw,.inr e⟩).elim
      exact e
    obtain ⟨y,r,n⟩ := bound
    refine ⟨y,r,?_⟩
    intro x z
    obtain ⟨i,iw,rfl⟩ := a _ z
    obtain ⟨X,p₁,xs⟩ := t _ z
    rw [← map_at hm p₁] at xs
    have iy := n _ iw
    rw [seed_pull_function_read k m j l iw] at iy
    exact (v.2 y (below_top r) _).mpr ⟨_,iy,xs⟩
  exact ⟨_,w,fun _ z => (u ⟨_,z⟩).elim⟩


theorem wideTrans (w : V.mem κ θ) (h : V.Cofinality θ θ)
    (v : levels V θ H) (c : V.AtMost Y κ) (t : V.isTrans Y) : V.mem Y (V.app H θ) := by
  apply wideRank w h v Y c
  intro x xy
  by_contra no
  obtain ⟨D,d⟩ := V.cut Y (V.env (V.app H θ)) (fun s => ¬ V.mem (s 0) (s 1)) (by sets16410)
  change ∀ y, V.mem y D ↔ V.mem y Y ∧ ¬ V.mem y (V.app H θ) at d
  obtain ⟨y,a,l⟩ := V.laws.foundation D (nonempty_set ((d x).mpr ⟨xy,no⟩))
  obtain ⟨p,q⟩ := (d _).mp a
  apply q
  apply wideRank w h v _ (ZFCModel.trans (sub_bound (t _ p)) c)
  intro z zy
  by_contra bad
  exact l _ zy ((d z).mpr ⟨t _ p _ zy,bad⟩)

end IU13B2.Dyadic.InternalTree.Loom
