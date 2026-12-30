import B2RowLimit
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

theorem rowLimit.power (v : rowLimit V κ W) (a : V.mem x (V.app W κ)) :
    V.mem (V.power x) (V.app W κ) :=
  rank_limit_power_closed v.levelsOk v.ord v.next a

theorem rowLimit.codes (v : rowLimit V κ W) (G : SharpEMDecoder V) :
    V.mem G.C (V.app W κ) := by
  have w := v.levelsOk.ordinals v.ord (at_top _ _) _ v.infinite
  have p := v.product w w G.literal.1
  obtain ⟨O,b⟩ := V.cartesian V.omega (V.power G.P)
  obtain ⟨X,z⟩ := V.cartesian (V.power O) (V.power G.P)
  obtain ⟨Y,l⟩ := V.cartesian X V.omega
  have a := v.product (v.power (v.product w (v.power p) b)) (v.power p) z
  apply rank_subset_mem v.levelsOk (v.product a w l)
  intro x u
  obtain ⟨e,k,i,f,m,y,rfl,_⟩ := (G.literal.2.1 _).mp u
  exact (product_entry l _ _).mpr ⟨(product_entry z _ _).mpr
    ⟨column_map b f,column_map G.literal.1 m⟩,y⟩

theorem rowLimit.rel {p : V.obj → V.obj → Prop}
    (v : rowLimit V κ W) (a : V.mem A (V.app W κ)) (b : V.mem B (V.app W κ))
    (r : V.Rel A B R p) : V.mem R (V.app W κ) := by
  obtain ⟨P,u⟩ := V.cartesian A B
  exact rank_subset_mem v.levelsOk (v.product a b u) (fun _ t => (u _).mpr (r.1 _ t))

theorem rowLimit.env (v : rowLimit V κ W) (a : V.mem U (V.app W κ))
    (m : ∀ z, V.mem z E → V.Map z V.omega U) : V.mem E (V.app W κ) := by
  obtain ⟨P,u⟩ := V.cartesian V.omega U
  have w := v.levelsOk.ordinals v.ord (at_top _ _) _ v.infinite
  exact rank_subset_mem v.levelsOk (v.power (v.product w a u))
    (fun _ t => column_map u (m _ t))

theorem rowLimit.frame (v : rowLimit V κ W) (a : V.mem U (V.app W κ))
    (fr : sharpEMTicketFrame V V.empty U G.C E R) :
    V.mem E (V.app W κ) ∧ V.mem R (V.app W κ) := by
  obtain ⟨J,_,_,env,eq,rfl,rfl⟩ := fr
  have y := v.env a (fun _ t => (env _).mp t)
  have c := v.codes G
  rw [eq] at c
  exact ⟨y,rank_subset_mem v.levelsOk (v.product c y J.nodes) (fun _ u => ((J.truth _).mp u).1)⟩


end IU13B2.Dyadic.InternalTree.Loom
