import B2TargetFiber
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

theorem targetSubsetImage (e : Elementary V X Y j)
    (ty : V.isTrans Y) (u : V.mem A X) (v : V.mem B X) (s : V.sub A B) :
    V.sub (V.app j A) (V.app j B) := by
  have h := e.transfer3 (((Emb.member V 2 0).imp (Emb.member V 2 1)).all 2) u v u
  simp (disch := decide) only [Function.update_self,Function.update_of_ne] at h
  exact fun x r => h.mp (fun _ _ g => s _ g) _ (ty _ (e.1.2 _ u).1 _ r) r

theorem issuedEdge.seedIn (a : issuedEdge V A T f) (ta : V.isTrans A)
    (tt : V.isTrans T) (fm : V.Map f A T) (m : V.mem x a.I) :
    V.mem x (V.app a.j a.K) := by
  obtain ⟨_,_,_,D,_,_,_,_,_,_,_,o,c⟩ := actual_aligned_chosen a.issuer ta tt fm a.edge
  have d := o.seeds.coordinates
  have r := a.issuer
  have low := issuer_below r
  have b := targetSubsetImage r.el r.ty
    (low _ (d.domains.2 _ m).1) (low _ c.domain)
  exact b (fun z y => (c.tuples z).mpr ⟨_,(d.lengths.2 _ m).1,(d.stock x m z).mp y⟩) _ (o.sections _ m).1

theorem issuedEdge.fixesWord (b : issuedEdge V T X q) (low : V.sub ℓ b.κ)
    (nw : V.mem n V.omega) (w : V.Map f n ℓ) (u : V.mem f T) :
    V.app b.j f = f := by
  have e := b.issuer
  have l := issuer_below e
  have t := e.r.trans e.θo (at_top _ _)
  have y := seed_images e.el t e.ty (t _ (l _ e.ax) _ u)
    (l _ (rank_omega_mem e.h e.v)) nw w
  apply V.laws.ext
  intro x
  rw [y]
  constructor
  · rintro ⟨i,v,rfl⟩
    rw [e.fixed _ (low _ (w.2 _ v).1)]
    exact (w.2 _ v).2
  intro g
  obtain ⟨i,v,rfl⟩ := w.1 _ g
  exact ⟨i,v,by rw [e.fixed _ (low _ (w.2 _ v).1)]⟩


end IU13B2.Dyadic.InternalTree.Loom
