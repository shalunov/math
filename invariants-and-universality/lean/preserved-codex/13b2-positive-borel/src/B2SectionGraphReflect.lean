import B2SectionGraphSizing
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


theorem innerEmbedding.backCount (e : innerEmbedding V X Y j)
    (wx : V.mem V.omega X) (wy : V.mem V.omega Y) (q : V.mem Q X) (d : V.mem D X)
    (c₀ : foldCount V V.omega (V.app j D) (V.app j Q)) : stageCount V D Q := by
  have r : foldCount V (V.app j V.omega) (V.app j D) (V.app j Q) := by
    rwa [e.sameOmega wx wy]
  apply foldCount.iff.mp
  exact (e.read (foldCount.ticket V 0 1 2) (push V.omega (push D (V.env Q)))
    (by rintro (_|(_|n)); exact wx; exact d; exact q)).mpr r

theorem innerEmbedding.sectionChart (e : innerEmbedding V X Y j)
    (wx : V.mem V.omega X) (wy : V.mem V.omega Y)
    (sub : V.sub Y B) (l : sectionLocal V B V.omega (V.app j D))
    (cq : stageCount V X Q) (tq : V.isTrans Q)
    (d : V.mem D X) (td : V.isTrans D) (m : V.mem p X) (f : Elementary V Q D p) :
    stageChart V Q D p := by
  obtain ⟨q,g,gx,r,a⟩ := cq
  have ty : relativeTicket V (fun _ s => V.isTrans (s 0)) := by
    apply relativeTicket.inside
    apply relativeTicket.sub
  have t := (e.read ty (V.env Q) (fun _ => q)).mp tq
  have b := (e.read (relativeTicket.map V 0 1 2) (push g (push Q (V.env V.omega)))
    (by rintro (_|(_|n)); exact gx; exact q; exact wx)).mp r
  change V.Map (V.app j g) (V.app j Q) (V.app j V.omega) at b
  rw [e.sameOmega wx wy] at b
  have c := (e.read (foldInj.ticket V 0) (V.env g) (fun _ => gx)).mp ((foldInj.iff r).mpr a)
  have h := (e.read (relativeTicket.map V 0 1 2) (push p (push Q (V.env D)))
    (by rintro (_|(_|n)); exact m; exact q; exact d)).mp f.1
  have w {z} (zm : V.mem z X) := sub _ (e.map.2 _ zm).1
  have k := l _ (w q) t _ (w gx) b c _ (w m) h
  exact ⟨tq,td,f,e.backCount wx wy m d k.1,e.backCount wx wy q d k.2⟩

end IU13B2.Dyadic.InternalTree.Loom
