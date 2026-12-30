import B2FixedTreeShared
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

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}

theorem fixedSource.evaluate (r : rawFactor a₁ i)
    (p : fixedSource a₁ x) :
    ∃ f s D, V.mem f A ∧ V.mem s a₁.I ∧ V.Map (V.app j f) D (V.app j A) ∧
      V.atPair (V.app j f) s (V.app i (V.app a₁.q x)) := by
  have w := p.sub
  obtain ⟨f,s,D,B,fx,l,g,m,u,rfl⟩ := p
  have h := a₁.issuer
  have t := h.r.trans h.θo (at_top _ _)
  have sub := issuer_below h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,c⟩ := actual_aligned_chosen h a₁.before a₁.after a₁.step.1 a₁.edge
  rw [← map_at a₁.edge.table m] at u
  have z := ((a₁.edge.read₁ _ _ g.1).mp u).2
  have a := sub _ h.ax
  have b := elementary_literal_map_image h.el t h.ty (sub _ (rank_subset_mem h.v c.domain g.1))
    a (t _ a _ fx) g.2.map
  exact ⟨f,s,_,fx,l,b,by rw [r.eval _ _ w]; exact (b.2 _ z).2⟩

theorem fixedSource.total (r : rawFactor a₁ i) (ka : V.mem a₁.K A)
    (fx : V.mem f A) (m : V.Map f a₁.K A) (s : V.mem k a₁.I) :
    fixedSource a₁ (V.ordered f k) ∧
    V.app i (V.app a₁.q (V.ordered f k)) = V.app (V.app j f) k := by
  have sub : V.sub a₁.K a₁.K := fun _ w => w
  have p : fixedSource a₁ (V.ordered f k) :=
    ⟨f,k,_,_,fx,s,⟨sub,LevyGraph.of_map m⟩,(a₁.edge.table.2 _
      ((V.laws.power_spec _ _).mpr sub)).2,
      (a₁.edge.read₁ _ _ sub).mpr ⟨s,(a₁.images ka).1 _ s⟩,rfl⟩
  exact ⟨p,r.eval _ _ p.sub⟩

theorem fixedSource.separate (r : rawFactor a₁ i) (ka : V.mem a₁.K A)
    (a : chartLists V A) (c : fixedSelect V A)
    (p : fixedSource a₁ x) (q : fixedSource a₁ y)
    (u : V.mem z (V.app i (V.app a₁.q x))) (v : ¬ V.mem z (V.app i (V.app a₁.q y))) :
    ∃ w, fixedSource a₁ w ∧ V.mem (V.app a₁.q w) (V.app a₁.q x) ∧
      ¬V.mem (V.app a₁.q w) (V.app a₁.q y) := by
  have h := a₁.issuer
  have tx := h.r.trans h.θo (at_top _ _)
  have ax := issuer_below h _ h.ax
  have sub := tx _ ax
  obtain ⟨f,l,D,fa,li,m,t⟩ := p.evaluate r
  obtain ⟨g,k,B,ga,ki,n,o⟩ := q.evaluate r
  obtain ⟨b,R',S',bi,ra,sa,b₁,b₂⟩ := a₁.combine a li ki
  obtain ⟨U,ua,G',g',gm,w⟩ := c _ ka _ fa _ ga _ ra _ sa
  have jg := elementary_literal_map_image h.el tx h.ty (sub _ ka) (sub _ ua) (sub _ g') gm
  obtain ⟨j',j₀,eq'⟩ := fixedRestrict h.el tx h.ty ax
  have ay := h.el.map_trans h.ty ax a.trans
  have sl := w.move j₀ a.trans ay ka fa ga ra sa g'
  rw [eq' _ ka,eq' _ fa,eq' _ ga,eq' _ ra,eq' _ sa,eq' _ g'] at sl
  obtain ⟨stock,pure⟩ := a₁.images ka
  have zy := ay _ (pair_domain m t).2 _ u
  have new := sl _ _ (jg.2 _ (stock _ bi)).2 z zy
    ⟨l,stock _ li,b₁,_,t,k,stock _ ki,b₂,_,o,u,v⟩
  have e := new.read pure (stock _ li) (stock _ ki) b₁ b₂ m n
  rw [map_at m t,map_at n o] at e
  obtain ⟨d,eq⟩ := fixedSource.total r ka g' (fixedMapUp (a.trans _ ua) gm) bi
  rw [← eq] at e
  have w' := (a₁.edge.map.2 _ d.sub).1
  exact ⟨_,d,(r.el.mem_iff w' (a₁.edge.map.2 _ p.sub).1).mp e.1,
    fun l' => e.2 ((r.el.mem_iff w' (a₁.edge.map.2 _ q.sub).1).mpr l')⟩

end IU13B2.Dyadic.InternalTree.Loom
