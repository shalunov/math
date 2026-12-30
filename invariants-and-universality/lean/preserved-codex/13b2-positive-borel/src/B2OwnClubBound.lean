import B2OwnClubUpper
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


theorem omegaOneGood.slot_bound (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (v : levels V κ H) (m : V.Map e (V.app H κ) κ) (u : V.Map f κ κ) (b : V.mem β κ) :
    ∃ r, V.Map r κ κ ∧ ∀ j, V.mem j κ → V.mem β (V.app r j) ∧
      V.mem (V.app f j) (V.app r j) ∧
      ∀ x, V.mem x (V.app H j) → V.mem (V.app e x) (V.app r j) := by
  obtain ⟨R,q⟩ := V.relate κ κ (push β (push f (push H (V.env e)))) (fun s =>
    V.mem (s 2) (s 1) ∧ (∀ y, V.atPair (s 3) (s 0) y → V.mem y (s 1)) ∧
      ∀ Z, V.atPair (s 4) (s 0) Z → ∀ x, V.mem x Z → ∀ y, V.atPair (s 5) x y → V.mem y (s 1))
    (by sets16410)
  change V.Rel κ κ R (fun i j => V.mem β j ∧ (∀ y, V.atPair f i y → V.mem y j) ∧
    ∀ Z, V.atPair H i Z → ∀ x, V.mem x Z → ∀ y, V.atPair e x y → V.mem y j) at q
  have o := h.1.1
  obtain ⟨_,w⟩ := v.1
  obtain ⟨r,a,l⟩ := select q (by
    intro i d
    obtain ⟨g,t,s⟩ := chartRestrict m (v.mono o (at_top _ _) d) (fun _ a => a)
    obtain ⟨j,y,z⟩ := rank_level_small h v d
    obtain ⟨k,c,n⟩ := regularSmallImage h.2.2.1 y z t
    obtain ⟨j',w',b',e'⟩ := p.upper h b (u.2 _ d).1
    obtain ⟨k',c',i',l'⟩ := p.upper h w' c
    refine ⟨k',c',o.2.1 _ c' _ i' _ b',fun _ t => (map_at u t) ▸ o.2.1 _ c' _ i' _ e',?_⟩
    intro X Y x z a η
    rw [← map_at w Y] at z
    rw [← map_at m η,← s _ z]
    exact o.2.1 _ c' _ l' _ (n _ z))
  exact ⟨r,a,fun j d => ⟨(l j d).1,(l j d).2.1 _ (u.2 _ d).2,fun x z =>
    (l j d).2.2 _ (w.2 _ (below_top d)).2 _ z _ (m.2 _ (v.mono o (at_top _ _) d _ z)).2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
