import B2TowerImage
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

/-- Two literal adjacent issuers cannot give the square on a first
    carrier containing the second power set of the critical point.
    All fibers, products, and the diagonal are internal to V. -/
theorem issuedEdge.noTower (a : issuedEdge V A T f) (b : issuedEdge V T X q)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T) (cl : seedClosed V a.κ A)
    (old : V.mem (V.power (V.power a.κ)) A)
    (h : Inaccessible V μ) (sm : V.mem a.κ μ) (lt : V.mem μ a.ℓ)
    (wide : V.mem a.ℓ b.κ) : ¬ meetsNext a b := by
  intro mt
  have u := a.issuer
  have km := tuplesLow u.v u.h u.kδ (fun z => (a.edge.tuples z).mp)
  have pm := rank_power_mem u.h u.v (u.v.ordinals u.h.1.1 (at_top _ _) _ u.kδ)
  obtain ⟨P,p⟩ := V.cartesian a.K (V.power a.κ)
  obtain ⟨U,d⟩ := V.cartesian V.omega a.ℓ
  obtain ⟨Z,t⟩ := V.cartesian (V.power U) (V.power P)
  have lo := ord_mem u.h.1.1 u.ellδ
  obtain ⟨W,v⟩ := u.v.restrict u.h.1.1 (u.h.1.1.1 _ u.ellδ _ lt)
  have size := targetSize h v sm lo lt (fun z => (a.edge.tuples z).mp) p d t
  have y₁ := column_product u.h u.v km pm p
  have y₂ := rank_power_mem u.h u.v y₁
  have sub := issuer_below u
  have tr := u.r.trans u.θo (at_top _ _)
  obtain ⟨y,yp,no⟩ := targetDiagonal u.el.1 (tr _ (sub _ y₂)) t size
  have yt := a.pullTarget b ta old wide mt.1 _ yp
  obtain ⟨g,s,n,r,nw,m,i,hit,uniq⟩ :=
    a.hullValue b ta tt fm cl wide mt yt ((b.lowFixed wide).2 _ yp)
  obtain ⟨C,c,k⟩ := graphFiber.code u.el tr u.ty (sub _ km) (sub _ pm) (sub _ y₁)
    (sub _ y₂) p (sub _ r) i hit uniq
  exact no s C (tuplesBelow d m nw) c (fun x z => k x (a.powersIn.1 x z))


end IU13B2.Dyadic.InternalTree.Loom
