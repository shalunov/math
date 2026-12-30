import B2SectionLocalTrace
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


theorem stageMediator.restrictIssuer (p₀ : stageMediator V Q Y D v π e)
    (cl : regularClosure V Y V.omega)
    (a : V.mem A Y) (b : V.mem B Y) (u : V.mem H Y) (z : V.mem μ Y)
    (l : V.mem ℓ Y) (i₀ : V.mem I Y) (k₀ : V.mem K Y)
    (r : issuedRestriction V (V.app e A) (V.app e B) (V.app e H)
      (V.app e μ) (V.app e ℓ) (V.app e I) (V.app e K)) :
    issuedRestriction V A B H μ ℓ I K := by
  have e₀ := p₀.lift
  have ty := p₀.graph.target
  have d := innerEmbedding.ofFull e₀ ty p₀.full
  have g : V.Map H A B := (d.read (relativeTicket.map V 0 1 2) (push H (push A (V.env B)))
    (by rintro (_|_|n); exact u; exact a; exact b)).mpr r.graph
  have t : relativeTicket V (fun _ s => V.isTrans (s 0)) := by
    apply relativeTicket.inside
    apply relativeTicket.sub
  have m := (d.member z a).mp r.critical
  have k := (d.member k₀ a).mp r.domain
  have pull {x L} (h : V.mem x A) (lm : V.mem L Y) (f : V.sub (V.app e L) (V.app (V.app e H) (V.app e x))) :
      V.sub L (V.app H x) := by
    have w := e₀.atPair ty p₀.full u (g.2 _ h).2
    rw [map_at r.graph w] at f
    exact (e₀.sub_iff ty p₀.full lm (ty _ b _ (g.2 _ h).1)).mp f
  refine ⟨(d.read t (V.env A) (fun _ => a)).mpr r.source,
    (d.read t (V.env B) (fun _ => b)).mpr r.target,g,
    (p₀.blank cl.1).seeds cl.2.2.2.2.1 cl.1 l i₀ r.labels,
    (d.read (fixedPure.ticket V 0) (V.env K) (fun _ => k₀)).mpr r.pure,
    m,k,pull k i₀ r.cover,pull m l r.jump,(d.member l b).mp r.width,?_⟩
  exact (subtreeRead.iff g).mp ((d.read (subtreeRead.formula V 0 1 2 3)
    (push A (push B (push H (V.env I))))
    (by rintro (_|_|_|n); exact a; exact b; exact u; exact i₀)).mpr
      ((subtreeRead.iff r.graph).mpr r.span))

end IU13B2.Dyadic.InternalTree.Loom
