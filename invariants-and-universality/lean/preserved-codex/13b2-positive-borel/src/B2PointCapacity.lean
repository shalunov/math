import B2IssuerInaccessible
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

theorem issuedEdge.pointCapacity (a : issuedEdge V A T f) (b : issuedEdge V T X q)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T) (cl : seedClosed V a.κ A)
    (wide : V.mem a.ℓ b.κ) (mt : meetsNext a b)
    (inside : V.sub B T) (low : V.sub B b.κ) (below : V.sub B (V.app a.j a.κ)) :
    V.AtMost B (V.power a.ℓ) := by
  have u := a.issuer
  have km := tuplesLow u.v u.h u.kδ (fun z => (a.edge.tuples z).mp)
  have k := u.v.ordinals u.h.1.1 (at_top _ _) _ u.kδ
  obtain ⟨P,p⟩ := V.cartesian a.K a.κ
  obtain ⟨U,d⟩ := V.cartesian V.omega a.ℓ
  obtain ⟨Z,t⟩ := V.cartesian (V.power U) (V.power P)
  have h := a.inaccessible
  obtain ⟨W,v⟩ := u.v.restrict u.h.1.1 u.kδ
  have words := seedCardinality v h (fun z => (a.edge.tuples z).mp)
  have pk := targetProduct h (V.refl_bound _) p words (V.refl_bound _)
  have ge := sub_bound ((ord_mem u.h.1.1 u.ellδ).1 _ u.kell)
  have ul := targetProduct h ge d (V.trans (sub_bound (h.1.1.1 _ h.2.1)) ge) (V.refl_bound _)
  have size := targetProduct h (V.trans ge (into_power _ _)) t
    (power_mono ul) (power_mono (V.trans pk ge))
  refine V.trans ?_ size
  have y₁ := column_product u.h u.v km k p
  have pp := issuer_below u _ (rank_power_mem u.h u.v y₁)
  have sub := u.r.trans u.θo (at_top _ _) _ pp
  obtain ⟨R,r⟩ := V.relate B Z (V.env a.j) (fun v =>
    ∃ s C m, v 1 = V.ordered s C ∧ V.atPair (v 2) C m ∧ V.atPair m s (v 0) ∧
      ∀ x, V.atPair m s x → x = v 0) (by sets16410)
  change V.Rel B Z R (fun y w => ∃ s C m, w = V.ordered s C ∧ V.atPair a.j C m ∧
    V.atPair m s y ∧ ∀ x, V.atPair m s x → x = y) at r
  apply disjoint_codes r
  · intro y m
    obtain ⟨s,C,a',c,hit,uniq⟩ := a.boundedValue b ta tt fm cl wide mt p d
      (inside _ m) (low _ m) (below _ m)
    exact ⟨_,(product_entry t _ _).mpr ⟨a',c⟩,s,C,_,rfl,(u.el.1.2 _ (sub _ c)).2,hit,uniq⟩
  rintro y z _ _ _ _ ⟨s,C,m,rfl,o,read,_⟩ ⟨s',C',m',w,o',_,eq⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj w
  rw [←map_at u.el.1 o,map_at u.el.1 o'] at read
  exact eq _ read



end IU13B2.Dyadic.InternalTree.Loom
