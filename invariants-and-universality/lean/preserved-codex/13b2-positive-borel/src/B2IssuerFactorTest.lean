import B2IssuerSquare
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

/-- The actual adjacent square, with no reference to a selected history
    or its copy positions. -/
def meetsNext (a : issuedEdge V A T f) (b : issuedEdge V T X q) :=
  V.app b.j T = V.app a.j A ∧ ∀ x, V.mem x A → V.app b.j (V.app f x) = V.app a.j x

theorem issuedEdge.factorTest (a : issuedEdge V A T f)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T)
    (cl : seedClosed V a.κ A) :
    ∃ c, Elementary V T (V.app a.j A) c ∧
      (∀ x, V.mem x a.ℓ → V.mem x T ∧ V.app c x = x) ∧
      (∀ x, V.mem x A → V.app c (V.app f x) = V.app a.j x) ∧
      ∀ X q (b : issuedEdge V T X q), V.isTrans X → V.Map q T X → V.sub a.ℓ b.κ →
        (meetsNext a b ↔ V.app b.j T = V.app a.j A ∧ V.sub c b.j) := by
  obtain ⟨ls,_,span,words⟩ := a.literalSpan ta tt fm cl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,w,d⟩ := actual_aligned_chosen a.issuer ta tt fm a.edge
  obtain ⟨c,h,cv,sq⟩ := issuer_ordinals a.issuer w d (a.containsCritical ta cl)
  have l := ord_mem a.issuer.h.1.1 a.issuer.ellδ
  have wl := l.1 _ a.issuer.kell _ a.issuer.ωκ
  have fix := fixed_on_covered tt h l.1 cv
  have ty := a.issuer.el.map_trans a.issuer.ty (issuer_below a.issuer _ a.issuer.ax) ta
  refine ⟨c,h,fix,sq,?_⟩
  intro X q b tx qm k
  have z := b.issuer
  have bx := issuer_below z _ z.ax
  have tr := z.r.trans z.θo (at_top _ _)
  constructor
  · rintro ⟨eq,agree⟩
    have aq := (z.el.1.2 _ bx).2
    rw [eq] at aq
    refine ⟨eq,actual_aligned_span (reflexiveInclusion V) tt fm span z.el tr z.ty aq h
      (fun x m => (sq x m).trans (agree x m).symm) ?_⟩
    intro t v tT
    obtain ⟨n,nw,mt⟩ := words t v
    obtain ⟨p,_,p₀,p₁,_⟩ := actual_aligned_issuer (reflexiveInclusion V)
      b.issuer tt tx qm b.edge
    change Elementary V T (V.app b.j T) p at p₀
    change V.sub p b.j at p₁
    have app (x) (u : V.mem x T) := (map_at z.el.1 (p₁ _ (p₀.1.2 _ u).2)).symm
    have ty' := z.el.map_trans z.ty bx tt
    exact (seed_congr h p₀ tt ty ty' tT (ls _ wl) nw mt
      (fun x e => (fix _ e).2.trans ((app x (ls _ e)).trans (z.fixed _ (k _ e))).symm)).trans (app _ tT)
  rintro ⟨eq,sub⟩
  exact ⟨eq,fun x m => (map_at z.el.1 (sub _ (h.1.2 _ (fm.2 _ m).1).2)).trans (sq x m)⟩


end IU13B2.Dyadic.InternalTree.Loom
