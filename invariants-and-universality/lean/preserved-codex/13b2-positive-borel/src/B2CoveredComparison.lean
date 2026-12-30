import B2CopySupports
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

/-- For a fixed target and prescribed root, build the comparison
    at an arbitrary retained position by testing coverage of ordinal
    intervals. No comparison map or agreement on tuples is supplied. -/
theorem issuedEdge.coveredComparison (a : issuedEdge V (V.app L i) (V.app L j) f)
    (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (sub : V.sub B V.omega) (root : N₀.Map π₀ (ι.j (V.app L V.empty)) Q₀)
    (ib : V.mem i B) (jb : V.mem j B) (ij : V.atPair I i j) (ff : StageArrow V J i j f)
    (pos : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) s₀)
    (q : ι.j (V.app a.j (V.app L i)) = Q₀)
    (g₀ : StageArrow V J V.empty i r)
    (b₀ : ∀ x, V.mem x (V.app L V.empty) → N₀.atPair π₀ (ι.j x) (ι.j (V.app a.j (V.app r x))))
    (h : ∀ v, V.mem v B → v ≠ V.empty → TreeStep V I v i →
      ∃ u ρ g, ∃ b : issuedEdge V (V.app L u) (V.app L v) ρ,
        earlierEdge V L I J B i v u ρ g a.κ b ∧ seesInterval ι (V.app L i) b.ℓ s₀) :
    N₀.sub s₀ (ι.j a.j) ∧ NominalOldStep ι (V.app L i) (V.app L j) f Q₀ s₀ := by
  have iw := sub _ ib
  have jw := sub _ jb
  have fm := (orig.admissible _ _ _ iw jw (.inr ij) ff).1
  have z := a.issuer
  obtain ⟨d₁,d₂,t,h₁⟩ := actual_aligned_issuer_reading ι z (orig.ranks _ iw) (orig.ranks _ jw) fm a.edge
  rw [q] at d₂
  have el := actual_inclusion_elementary ι z.el
  have tx := Rise.trans_image ι (z.r.trans z.θo (at_top _ _))
  have ty := Rise.trans_image ι z.ty
  have trace := a.compareIntervals orig lm sub ib pos h
  have ri : TreeStep V I V.empty i := by
    have v := pos.2.1
    rw [← ι.zero] at v
    exact v.imp (ι.inj _ _) ((ι.graph _ _ _).mp)
  have gr := (orig.admissible _ _ _ V.laws.infinity.1.1 iw ri g₀).1
  have ax := issuer_below z _ z.ax
  have hist := trace.complete orig lm sub ib pos el tx ty d₂ g₀
    (fun u₁ g => by rw [lift_app ι z.el.1 ((z.r.trans z.θo (at_top _ _)) _ ax _ (gr.2 _ g).1)]
                    exact b₀ _ g)
  have st := actual_aligned_history ι orig fw tr lm sub ib root pos el tx ty d₂ hist
  exact ⟨st,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a.issuer,a.edge,_,_,_,t,el,tx,ty,d₁,d₂,st,h₁⟩

end IU13B2.Dyadic.InternalTree.Loom
