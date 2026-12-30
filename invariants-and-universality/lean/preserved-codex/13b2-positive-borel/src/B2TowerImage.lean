import B2TowerTuples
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

theorem issuedEdge.hullValue (a : issuedEdge V A T f) (b : issuedEdge V T X q)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T) (cl : seedClosed V a.κ A)
    (wide : V.mem a.ℓ b.κ) (mt : meetsNext a b)
    (yt : V.mem y T) (fixed : V.app b.j y = y) :
    ∃ g s n, V.mem g (V.app a.W a.δ) ∧ V.mem n V.omega ∧ V.Map s n a.ℓ ∧
      V.mem s (V.app a.j a.K) ∧ V.atPair (V.app a.j g) s y ∧
      ∀ z, V.atPair (V.app a.j g) s z → z = y := by
  have u := a.issuer
  have v := b.issuer
  have sub := (ord_mem v.h.1.1 v.kδ).1 _ wide
  obtain ⟨_,_,span,words⟩ := a.literalSpan ta tt fm cl
  have ri := u.r.trans u.θo (at_top _ _)
  have rt := u.v.trans u.h.1.1 (at_top _ _)
  have o := V.laws.infinity.1.1
  have l := issuer_below u
  rcases span _ yt with ⟨x,p,rfl⟩|⟨g,s,r,i,t,h,d⟩
  · have x₀ := rt _ u.ax _ p
    have z₀ := rt _ (rank_omega_mem u.h u.v) _ o
    have zx := rank_limit_closed_ordered u.v u.h.1.1 (inaccessible_no_last_rank u.h) z₀ x₀
    have g₀ := rank_pair_mem u.h u.v zx zx
    have q : V.atPair (V.singleton (V.ordered V.empty x)) V.empty x :=
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)
    have m (z) (k : V.atPair (V.singleton (V.ordered V.empty x)) V.empty z) : z = x :=
      (ordered_inj (M := V) (show V.ordered V.empty z = V.ordered V.empty x from
         ((V.laws.pair_spec _ _ _).mp k).elim id id)).2
    have own := u.fixed _ ((ord_mem u.h.1.1 u.kδ).1 _ u.ωκ _ o)
    have f₀ := (mt.2 _ p).symm.trans fixed
    have kg := (a.edge.tuples _).mpr ⟨_,o,blankWord V _⟩
    have km := tuplesLow u.v u.h u.kδ (fun z => (a.edge.tuples z).mp)
    have z := (u.el.mem_iff (l _ z₀) (l _ km)).mpr kg
    have hit := elementary_atPair_image u.el ri u.ty (l _ g₀) (l _ z₀) (l _ x₀) q
    rw [own] at z
    rw [own,f₀] at hit
    refine ⟨_,_,_,g₀,o,blankWord V _,z,hit,?_⟩
    intro z' r
    have z'Y := Emb.edge_mem u.ty (u.el.1.2 _ (l _ g₀)).1 r
    exact (actual_aligned_unique_at u.el ri u.ty (l _ g₀) (l _ z₀) (l _ x₀)
      m z' z'Y (by rwa [own])).trans f₀
  obtain ⟨n,nw,w⟩ := words _ i
  have z := b.fixesWord sub nw w t
  have tr := v.r.trans v.θo (at_top _ _)
  have low := tr _ (issuer_below v _ v.ax)
  have x := low _ (fm.2 _ r).1
  have u₀ := mt.2 g r
  have hit := elementary_atPair_image v.el tr v.ty x (low _ t) (low _ yt) h
  have yh := (v.el.1.2 _ x).1
  rw [u₀,z,fixed] at hit
  rw [u₀] at yh
  refine ⟨_,_,_,rt _ u.ax _ r,nw,w,a.seedIn ta tt fm i,hit,?_⟩
  intro y₁ m
  exact (actual_aligned_unique_at v.el tr v.ty x (low _ t) (low _ yt) d _
    (Emb.edge_mem v.ty yh m) (by rwa [u₀,z])).trans fixed


end IU13B2.Dyadic.InternalTree.Loom
