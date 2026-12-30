import B2SeedContains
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

variable (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (sub : V.sub B V.omega)
    (ib : V.mem i B)
    {a : issuedEdge V (V.app L i) (V.app L j) f}
    (h : scheduledIssuer ι L I J B D i j f r π₀ Q₀ a)
    (cl : seedClosed V a.κ (V.app L i))
    (covers : ∀ v, V.mem v B → V.atPair I v j → TreeStep V I v i)
    (left : V.sub (V.app D i) a.κ) (len : V.app D j = a.ℓ)

include orig sub ib h cl covers len in
theorem scheduledIssuer.inheritPast (next : V.sub a.ℓ κ)
    (v : V.obj) (vb : V.mem v B) (nz : v ≠ V.empty) (vj : TreeStep V I v j) :
    ∃ u ρ g, ∃ b : issuedEdge V (V.app L u) (V.app L v) ρ,
      earlierEdge V L I J B j v u ρ g κ b ∧ V.sub b.ℓ (V.app D j) := by
  have iw := sub _ ib
  have jw := sub _ h.keep
  have el := orig.admissible _ _ _ iw jw (.inr h.forward) h.arrow
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,w,d⟩ := actual_aligned_chosen a.issuer
    (orig.ranks _ iw) (orig.ranks _ jw) el.1 a.edge
  obtain ⟨t,p,cv,eq⟩ := issuer_ordinals a.issuer w d h.source
  have lo := (ord_mem a.issuer.h.1.1 a.issuer.ellδ).1 _ a.issuer.kell
  have fix := fixed_on_covered (orig.ranks _ jw) p (ord_mem a.issuer.h.1.1 a.issuer.ellδ).1 cv
  rw [len]
  obtain ⟨g,tg⟩ := orig.arrow _ _ (sub _ vb) jw vj
  rcases vj with rfl|s
  · exact ⟨i,f,g,a,⟨ib,h.forward,h.arrow,tg,cl,next,fun x m =>
      diagonal_arrow_fixed orig jw tg ((fix x m).1)⟩,fun _ m => m⟩
  have vi := covers _ vb s
  obtain ⟨u,ρ,g',b,⟨ub,uv,step,g₁,closed,le,fixed⟩,_⟩ := h.earlier _ vb nz vi
  refine ⟨u,ρ,g,b,⟨ub,uv,step,tg,closed,fun _ m => next _ (lo _ (le _ m)),?_⟩,fun _ m => lo _ (le _ m)⟩
  intro x m
  have xe := le _ m
  have xi := h.source _ xe
  have xv : V.mem x (V.app L v) := by
    have tu := orig.ranks _ (sub _ ub)
    have tv := orig.ranks _ (sub _ vb)
    have e := (orig.admissible _ _ _ (sub _ ub) (sub _ vb) (.inr uv) step).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,c⟩ := actual_aligned_chosen b.issuer tu tv e b.edge
    obtain ⟨_,l,k,_⟩ := issuer_ordinals b.issuer o c (b.containsCritical tu closed)
    exact (fixed_on_covered tv l (ord_mem b.issuer.h.1.1 b.issuer.ellδ).1 k _ m).1
  rw [orig.cocycle _ _ _ _ _ _ (sub _ vb) iw jw vi (.inr h.forward) g₁ h.arrow tg _ xv,fixed _ m]
  exact p.2.1 _ _ (el.1.2 _ xi).1 (fix x (lo _ xe)).1
    ((eq _ xi).trans ((a.issuer.fixed _ xe).trans (fix _ (lo _ xe)).2.symm))


end IU13B2.Dyadic.InternalTree.Loom
