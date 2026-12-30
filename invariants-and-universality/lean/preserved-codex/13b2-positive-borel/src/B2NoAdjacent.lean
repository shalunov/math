import B2IssuerCapacity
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

theorem highRow.inaccessible (r : highRow G a₀ d X f τ W A j i L β μ N)
    (h : Inaccessible V δ) : Inaccessible V μ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,law,_⟩ := r.same
  obtain ⟨m,o,c,s⟩ := lawfulWidth.iff.mp law
  exact s.critical h a₀.levelsOk c o m

theorem freshRecord.inaccessible (r : freshRecord G a₀ d c X τ W A f n u v j κ N)
    (h : Inaccessible V δ) : Inaccessible V κ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,law,_⟩ := r
  obtain ⟨m,o,k,s⟩ := lawfulWidth.iff.mp law
  exact s.critical h a₀.levelsOk k o m

/-- No two such literal issuers form the adjacent square. No
    rank assumption on A and no global correctness of a policy. -/
theorem issuedEdge.noAdjacent (a : issuedEdge V A T f) (b : issuedEdge V T X q)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T) (cl : seedClosed V a.κ A)
    (ha : Inaccessible V a.κ) (h : Inaccessible V μ) (hb : Inaccessible V b.κ)
    (sm : V.mem a.κ μ) (lt : V.mem μ a.ℓ) (wide : V.mem a.ℓ b.κ)
    (inside : V.sub b.κ T) : ¬ meetsNext a b := by
  intro mt
  have u := a.issuer
  have w := issuer_below u _ (u.v.ordinals u.h.1.1 (at_top _ _) _ u.kδ)
  have jo := u.el.map_ordinal u.ty w ha.1.1
  rcases ord_compare hb.1.1 jo with le|gt
  · have z := a.shortCapacity b ta tt fm cl h sm lt wide mt
      (fun _ m => inside _ (le _ m)) le (fun _ m => m)
    exact targetNoInjection V _ (V.trans (a.jumpLarge ha) z)
  have z := a.shortCapacity b ta tt fm cl h sm lt wide mt inside (fun _ m => m) (jo.1 _ gt)
  obtain ⟨d,db,e⟩ := hb.2.2.2 _ wide
  obtain ⟨t,tb,b₀⟩ := hb.2.2.2 _ db
  exact targetNoInjection V d (V.trans b₀ (V.trans (sub_bound (hb.1.1.1 _ tb)) (V.trans z e)))


end IU13B2.Dyadic.InternalTree.Loom
