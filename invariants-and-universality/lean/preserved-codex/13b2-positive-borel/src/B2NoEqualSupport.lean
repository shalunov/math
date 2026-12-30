import B2TargetBits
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

/-- At equality the next seed closure supplies the diagonal graph
    itself. Only the commuting equation is needed. -/
theorem issuedEdge.noEqualSupport (a : issuedEdge V A T f) (b : issuedEdge V T X q)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T)
    (cl : seedClosed V a.κ A) (cl' : seedClosed V b.κ T)
    (h : Inaccessible V a.ℓ) (eq : a.ℓ = b.κ) :
    ¬ (∀ x, V.mem x A → V.app b.j (V.app f x) = V.app a.j x) := by
  intro sq
  have u := a.issuer
  have v := b.issuer
  obtain ⟨W,w⟩ := u.v.restrict u.h.1.1 u.ellδ
  have words := (a.literalSpan ta tt fm cl).2.2.2
  have ih := seedCardinality w h words
  obtain ⟨D,d,limit,single⟩ := oneSeedStock u.v u.h u.ellδ
  have l : V.sub a.ℓ b.κ := by rw [eq]; exact fun _ g => g
  have z := V.laws.infinity.1.1
  have one := V.laws.infinity.1.2 _ z
  have c₀ : seedClosed V a.ℓ T := eq.symm ▸ cl'
  obtain ⟨dt,map⟩ := c₀ _ _ one d
  have k := tuplesLow w h u.kell (fun z => (a.edge.tuples z).mp)
  have p := a.edge.sourcePairs
  have bound := rank_power_mem h w (column_product h w k k p)
  obtain ⟨g,gm,gin,onto⟩ := inaccessible_rank_enumeration h w
  obtain ⟨b₀,bm,inj,_⟩ := V.inverse gm gin onto
  have kc : V.AtMost (V.power a.Z) a.ℓ :=
    V.trans (sub_bound (w.trans h.1.1 (at_top _ _) _ bound)) ⟨b₀,bm,inj⟩
  obtain ⟨U,t⟩ := V.cartesian a.I (V.power a.Z)
  have small := targetProduct h (V.refl_bound _) t ih kc
  have sub := issuer_below u
  have tr := u.r.trans u.θo (at_top _ _)
  have km := tuplesLow u.v u.h u.kδ (fun z => (a.edge.tuples z).mp)
  have pp := column_product u.h u.v km km p
  have pp' := sub _ (rank_power_mem u.h u.v pp)
  have zero := b.containsCritical tt cl' _ ((ord_mem v.h.1.1 v.kδ).1 _ v.ωκ _ z)
  obtain ⟨y,m,no⟩ := targetBits dt zero (fun t r => (single t r).1) t
    (V.trans small limit) u.el.1 (tr _ pp')
  have yt := map _ m
  obtain ⟨f₀,s,fg,is,si,hit,uniq⟩ := a.movingHull b ta tt fm cl l sq yt
  obtain ⟨C,c,bits⟩ := bitFiber.code u.el tr u.ty (sub _ km) (sub _ pp) pp' p (sub _ fg) si hit uniq
  apply no _ _ is c
  intro x e
  have seed := (a.edge.labels _).mpr (single x e).2
  have t₀ := v.r.trans v.θo (at_top _ _) _ (issuer_below v _ v.ax)
  have x₀ := t₀ _ (dt _ e)
  have same := b.fixesWord l one ((d _).mp e) (dt _ e)
  have cmp := graphAt_iff v.el (v.r.trans v.θo (at_top _ _)) v.ty (t₀ _ yt) x₀ x₀
  rw [same] at cmp
  exact cmp.symm.trans (bits _ (a.seedIn ta tt fm seed))


end IU13B2.Dyadic.InternalTree.Loom
