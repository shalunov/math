import B2RetainedOrdinals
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

/-- The short generators are not hypotheses of this criterion. A
    single root arrow and ordinal traces along the retained ancestors
    suffice for the whole comparison, even for a new position. -/
theorem issuedEdge.compareOrdinals (a : issuedEdge V (V.app L i) (V.app L j) f)
    (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (sub : V.sub B V.omega) (root : N₀.Map π₀ (ι.j (V.app L V.empty)) Q₀)
    (ib : V.mem i B) (jb : V.mem j B) (ij : V.atPair I i j) (ff : StageArrow V J i j f)
    (pos : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) s₀)
    (l : Elementary N₀ (ι.j a.Y) Y₁ c₁) (ty : N₀.isTrans Y₁)
    (q : N₀.app c₁ (ι.j (V.app a.j (V.app L i))) = Q₀)
    (g₀ : StageArrow V J V.empty i r)
    (b₀ : ∀ x, V.mem x (V.app L V.empty) →
      N₀.atPair π₀ (ι.j x) (N₀.app c₁ (ι.j (V.app a.j (V.app r x)))))
    (h : ∀ v, V.mem v B → v ≠ V.empty → TreeStep V I v i →
      ∃ u ρ g, ∃ b : issuedEdge V (V.app L u) (V.app L v) ρ,
        V.mem u B ∧ V.atPair I u v ∧ StageArrow V J u v ρ ∧ StageArrow V J v i g ∧
        seedClosed V b.κ (V.app L u) ∧ ∀ x, V.mem x b.ℓ →
          N₀.app s₀ (ι.j (V.app g x)) = N₀.app c₁ (ι.j (V.app a.j (V.app g x)))) :
    NominalOldStep ι (V.app L i) (V.app L j) f Q₀ s₀ := by
  have iw := sub _ ib
  have jw := sub _ jb
  have fm := (orig.admissible _ _ _ iw jw (.inr ij) ff).1
  obtain ⟨p,r₀,e,t,x,y,k,w⟩ := a.postCompose (orig.ranks _ iw) (orig.ranks _ jw) fm l ty
  rw [q] at y
  have z := a.issuer
  have ha := z.v.trans z.h.1.1 (at_top _ _) _ z.ax
  have trace : ordinalTrace ι L I J B i s₀ p := by
    intro v vb ne vi
    obtain ⟨u,ρ,g,b,ub,uv,fg,gg,sc,hit⟩ := h v vb ne vi
    refine ⟨u,ρ,g,b,ub,uv,fg,gg,sc,?_⟩
    have uw := sub _ ub
    have vw := sub _ vb
    have a₁ := (orig.admissible _ _ _ uw vw (.inr uv) fg).1
    have a₂ := (orig.admissible _ _ _ vw iw vi gg).1
    have sl := (b.literalSpan (orig.ranks _ uw) (orig.ranks _ vw) a₁ sc).1
    intro y₀ m₀
    rw [k _ (ha _ (a₂.2 _ (sl _ m₀)).1)]
    exact hit _ m₀
  have ri : TreeStep V I V.empty i := by
    have v := pos.2.1
    rw [← ι.zero] at v
    exact v.imp (ι.inj _ _) ((ι.graph _ _ _).mp)
  have gr := (orig.admissible _ _ _ V.laws.infinity.1.1 iw ri g₀).1
  have hist := trace.complete orig lm sub ib pos e t ty y g₀
    (fun u₁ g => by rw [k _ (ha _ (gr.2 _ g).1)]; exact b₀ _ g)
  have st := actual_aligned_history ι orig fw tr lm sub ib root pos e t ty y hist
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a.issuer,a.edge,_,_,p,r₀,e,t,ty,x,y,st,w⟩

end IU13B2.Dyadic.InternalTree.Loom
