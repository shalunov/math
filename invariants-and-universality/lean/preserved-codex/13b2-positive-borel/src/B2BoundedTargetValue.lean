import B2JumpImageSize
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

theorem transferIntersection {C : V.obj} (e : Elementary V X Y j)
    (ty : V.isTrans Y) (p : V.mem P X) (g : V.mem f X) (k : V.mem C X)
    (u : ∀ z, V.mem z C ↔ V.mem z P ∧ V.mem z f) :
    ∀ z, V.mem z (V.app j C) ↔ V.mem z (V.app j P) ∧ V.mem z (V.app j f) := by
  have h := e.transfer3 (((Emb.member V 3 0).iff
    ((Emb.member V 3 1).and (Emb.member V 3 2))).all 3) k p g
  simp (disch := decide) only [Function.update_self,Function.update_of_ne] at h
  have w := h.mp (fun z _ => u z)
  intro z
  exact ⟨fun v => (w _ (ty _ (e.1.2 _ k).1 _ v)).mp v,
    fun v => (w _ (ty _ (e.1.2 _ p).1 _ v.1)).mpr v⟩

theorem issuedEdge.boundedValue (a : issuedEdge V A T f) (b : issuedEdge V T X q)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T) (cl : seedClosed V a.κ A)
    (wide : V.mem a.ℓ b.κ) (mt : meetsNext a b)
    (p : V.Product a.K a.κ P) (d : V.Product V.omega a.ℓ U)
    (yt : V.mem y T) (yl : V.mem y b.κ) (yk : V.mem y (V.app a.j a.κ)) :
    ∃ s C, V.mem s (V.power U) ∧ V.mem C (V.power P) ∧ V.atPair (V.app a.j C) s y ∧
      ∀ z, V.atPair (V.app a.j C) s z → z = y := by
  have u := a.issuer
  obtain ⟨g,s,n,r,nw,m,i,hit,uniq⟩ := a.hullValue b ta tt fm cl wide mt yt (b.issuer.fixed _ yl)
  have km := tuplesLow u.v u.h u.kδ (fun z => (a.edge.tuples z).mp)
  have pk := u.v.ordinals u.h.1.1 (at_top _ _) _ u.kδ
  have y₁ := column_product u.h u.v km pk p
  have sub := issuer_below u
  have tr := u.r.trans u.θo (at_top _ _)
  obtain ⟨C,h⟩ := V.cut P (V.env g) (fun s => V.mem (s 0) (s 1)) (by sets16410)
  change ∀ z, V.mem z C ↔ V.mem z P ∧ V.mem z g at h
  have c : V.sub C P := fun _ v => ((h _).mp v).1
  have hc := transferIntersection u.el u.ty (sub _ y₁) (sub _ r)
    (sub _ (rank_subset_mem u.v y₁ c)) h
  have at₁ := fullRectangle.image u.el tr u.ty (sub _ km) (sub _ pk) (sub _ y₁) p i yk
  exact ⟨s,C,tuplesBelow d m nw,(V.laws.power_spec _ _).mpr c,
    (hc _).mpr ⟨at₁,hit⟩,fun z m => uniq _ ((hc _).mp m).2⟩


end IU13B2.Dyadic.InternalTree.Loom
