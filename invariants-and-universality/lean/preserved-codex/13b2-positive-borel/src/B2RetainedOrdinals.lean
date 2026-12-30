import B2SeedParallel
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

variable {X₁ : N₀.obj}

/-- At an arbitrary retained stage compare only the transported
    ordinals below the incoming lengths, once per ancestor. -/
def ordinalTrace (ι : Inclusion V N₀) (L I J B i : V.obj) (c p : N₀.obj) :=
  ∀ v, V.mem v B → v ≠ V.empty → TreeStep V I v i →
    ∃ u ρ g, ∃ b : issuedEdge V (V.app L u) (V.app L v) ρ,
      V.mem u B ∧ V.atPair I u v ∧ StageArrow V J u v ρ ∧ StageArrow V J v i g ∧
      seedClosed V b.κ (V.app L u) ∧ ∀ x, V.mem x b.ℓ →
        N₀.app c (ι.j (V.app g x)) = N₀.app p (ι.j (V.app g x))

theorem ordinalTrace.complete
    (hist : ordinalTrace ι L I J B i s₀ p₁)
    (orig : OriginalTreeDiagram V L I J F)
    (lm : V.Map L V.omega U) (sub : V.sub B V.omega) (ib : V.mem i B)
    (pos : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) s₀)
    (e : Elementary N₀ X₁ Y₁ p₁) (tx : N₀.isTrans X₁) (ty : N₀.isTrans Y₁)
    (aq : N₀.atPair p₁ (ι.j (V.app L i)) Q₀)
    (g₀ : StageArrow V J V.empty i r)
    (root : ∀ x, V.mem x (V.app L V.empty) → N₀.atPair π₀ (ι.j x) (N₀.app p₁ (ι.j (V.app r x)))) :
    NominalHistory ι L I J B i π₀ s₀ p₁ := by
  have iw := sub _ ib
  have ce := pos.2.2.1
  rw [lift_app ι lm iw] at ce
  have ax := (pair_domain e.1 aq).1
  have ta := orig.ranks _ iw
  have tq : N₀.isTrans Q₀ := (map_at e.1 aq) ▸ e.map_trans ty ax (Rise.trans_image ι ta)
  constructor
  · intro g x gg q
    rw [orig.unique _ _ _ _ gg g₀]
    exact root _ q
  intro v vb vn vi
  obtain ⟨u,ρ,g,b,ub,uv,f₀,g₁,sc,z⟩ := hist v vb vn vi
  have vw := sub _ vb
  have uw := sub _ ub
  have ge := orig.admissible _ _ _ vw iw vi g₁
  have f₁ := (orig.admissible _ _ _ uw vw (.inr uv) f₀).1
  obtain ⟨w,_,span,words⟩ := b.literalSpan (orig.ranks _ uw) (orig.ranks _ vw) f₁ sc
  have wl := (ord_mem b.issuer.h.1.1 b.issuer.ellδ).1 _ b.issuer.kell _ b.issuer.ωκ
  refine ⟨u,ρ,b.I,ub,uv,f₀,span,?_⟩
  intro j t gg h t₀
  rw [orig.unique _ _ _ _ gg g₁]
  obtain ⟨n,nw,q⟩ := words _ h
  exact seed_parallel ge (orig.ranks _ vw) ta t₀ (w _ wl) nw q ce tq e (tx _ ax) tx ty z

end IU13B2.Dyadic.InternalTree.Loom
