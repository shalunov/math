import B2RosterCopySupport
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


variable {C C' f₁ : V.obj}

theorem rebase.paste (r : rebase V X Y e A) (c : chartSmall V (V.app e B))
    (d : Count V D) (dx : V.mem D A) (td : V.isTrans A) (dt : V.isTrans D)
    (bx : V.mem B X) (ux : V.mem u X) (fx : V.mem f X)
    (a : V.Map f D C) (b : V.Map u C' X) (q : V.Map f₁ D B)
    (g : ∀ x, V.mem x D → V.atPair u (V.app f x) (V.app f₁ x)) :
    V.mem f₁ B := by
  have ma := r.source
  have dd := r.source _ r.low _ dx
  have xf := r.fixed D dx
  have test := (innerEmbedding.ofFull r.arrow ma r.target).read (chartPastes.ticket V 0 1 2 3)
    (push D (push B (push u (V.env f)))) (by rintro (_|_|_|n); exact dd; exact bx; exact ux; exact fx)
  change chartPastes V D B u f ↔ chartPastes V (V.app e D) (V.app e B) (V.app e u) (V.app e f) at test
  rw [xf] at test
  apply chartPastes.unique _ a b q g
  apply test.mpr
  obtain ⟨R,p⟩ := V.relate D (V.app e B) (push f₁ (V.env e))
    (fun s => ∃ z, V.atPair (s 2) (s 0) z ∧ V.atPair (s 3) z (s 1)) (by sets16410)
  change V.Rel D (V.app e B) R (fun x y => ∃ z, V.atPair f₁ x z ∧ V.atPair e z y) at p
  obtain ⟨j,m,w⟩ := select p (by
    intro x v
    have y := q.2 _ v
    have z := ma _ bx _ y.1
    exact ⟨_,(r.arrow.mem_iff z bx).mpr y.1,_,y.2,(r.arrow.1.2 _ z).2⟩)
  refine ⟨_,c.map d (c.contains dt d).1 m (fun _ u => u),m,?_⟩
  intro x v
  obtain ⟨z,l,h⟩ := w _ v
  have y := r.arrow.atPair ma r.target fx (a.2 _ v).2
  rw [r.fixed _ (td _ dx _ v)] at y
  refine ⟨_,y,_,r.arrow.atPair ma r.target ux (g _ v),?_⟩
  have t := (m.2 _ v).2
  rw [← map_at q l] at h
  rw [map_at r.arrow.1 h]
  exact t

end IU13B2.Dyadic.InternalTree.Loom
