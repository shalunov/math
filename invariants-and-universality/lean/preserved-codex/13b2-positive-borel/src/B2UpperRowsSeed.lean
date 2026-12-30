import B2UpperRowsEvents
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : rowQuotient V η H A B X T f I K Z P E F W p ℓ)

-- Generalizes the corresponding B2FiberAmalgam arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.projections (i : V.mem a I) (j₀ : V.mem b I) :
    ∃ t r s, V.mem t I ∧ V.mem r A ∧ V.mem s A ∧
      fixedProjection V (V.app f r) t a ∧ fixedProjection V (V.app f s) t b := by
  have s' := (c₀.labels _).mp i
  have r := (c₀.labels _).mp j₀
  obtain ⟨t,l,u,w⟩ := actual_distinct_seed_merge s' r.1
  obtain ⟨k,kw,b₀⟩ := l.1
  have m := b₀.map
  have ω : V.mem V.omega A := c₀.first.symm ▸ rank_omega_mem c₀.low c₀.col
  have one {x} (h : DistinctFiniteSeed V ℓ x) (o : ∀ y, RangeSeen V x y → RangeSeen V t y) :
      ∃ d, V.mem d A ∧ fixedProjection V (V.app f d) t x := by
    obtain ⟨n,nw,g⟩ := h.1
    obtain ⟨d,q,_,z⟩ := actual_distinct_seed_positions g.map m h.2 l.2 o
    have p' := fixedMapUp (V.omega_ord.1 _ kw) q
    have before := c₀.base.source _ ω _ nw
    have ld : V.mem d A := by
      rw [c₀.first] at before ω ⊢
      exact rank_map_mem c₀.low c₀.col before ω p'
    refine ⟨d,ld,?_⟩
    rw [chartPathPush c₀.base.arrow c₀.base.source c₀.base.target ω ld nw p']
    exact fixedProjection.ofPosition z q g.map m
  obtain ⟨d,e,v⟩ := one s' u
  obtain ⟨d',e',v'⟩ := one r w
  exact ⟨_,_,_,(c₀.labels _).mpr l,e,e',v,v'⟩

include c₀ in
theorem rowQuotient.pure : fixedPure V K := by
  intro g m t w
  obtain ⟨_,_,_,r⟩ := c₀.tuples _ m
  obtain ⟨i,_,rfl⟩ := r.1 _ w
  exact ⟨_,_,rfl⟩

-- Generalizes the corresponding B2FiberProjection arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.project (i : V.mem a I) (j₀ : V.mem b I) (t : V.mem r A)
    (l : fixedProjection V (V.app f r) a b) : ∃ u, fiberChange V f a b K K u := by
  obtain ⟨R,d⟩ := V.relate K K (push K (V.env r)) (fun s =>
    ∀ y, V.mem y (s 2) → fixedProjection V (s 3) (s 0) y → s 1 = y)
    (by unfold fixedProjection; int16410)
  change V.Rel K K R (fun x z => ∀ y, V.mem y K → fixedProjection V r x y → z = y) at d
  obtain ⟨u,m,s'⟩ := select d (fun x h => by
    by_cases t' : ∃ y, V.mem y K ∧ fixedProjection V r x y
    · obtain ⟨y,w,z⟩ := t'
      exact ⟨_,w,fun _ y' q => z.unique q c₀.pure w y'⟩
    exact ⟨_,h,fun _ w z => (t' ⟨_,w,z⟩).elim⟩)
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      ∀ y, V.mem y (s 0) → fixedProjection V (s 1) x y → V.atPair (s 2) x y) := by
    apply relativeTicket.inside
    apply relativeTicket.inside
    exact (fixedProjection.ticket _ _ _ _).imp (relativeTicket.atPair _ _ _ _)
  have z := c₀.base
  have v := (innerEmbedding.ofFull z.arrow z.source z.target).read rule
    (push K (push r (V.env u))) (by
      rintro (_|_|l')
      · exact z.small
      · exact t
      exact c₀.lowMap (c₀.allRows i) (c₀.allRows j₀) m)
  refine ⟨_,m,v.mp ?_ _ (z.cover _ i) _ (z.cover _ j₀) l⟩
  change ∀ x, V.mem x K → ∀ y, V.mem y K → fixedProjection V r x y → V.atPair u x y
  intro x w y p' t'
  rw [← s' _ w _ p' t']
  exact (m.2 _ w).2

-- Generalizes the corresponding B2FiberJointDomain arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.preimages (t : V.mem x I)
    (i : fiberIndex V I K f a D) (j₀ : fiberIndex V I K f b C)
    (r₀ : fiberChange V f x a K K r) (s₁ : fiberChange V f x b K K u) :
    ∃ L, fiberIndex V I K f x L ∧
      (∀ y, V.mem y L → V.mem (V.app r y) D) ∧ ∀ y, V.mem y L → V.mem (V.app u y) C := by
  obtain ⟨L,l⟩ := V.cut K (push r (push D (push u (V.env C)))) (fun s =>
    (∃ a, V.atPair (s 1) (s 0) a ∧ V.mem a (s 2)) ∧
    (∃ b, V.atPair (s 3) (s 0) b ∧ V.mem b (s 4))) (by int16410)
  change ∀ y, V.mem y L ↔ V.mem y K ∧ (∃ a, V.atPair r y a ∧ V.mem a D) ∧
    (∃ b, V.atPair u y b ∧ V.mem b C) at l
  have sub : V.sub L K := fun _ h => ((l _).mp h).1
  have rule : relativeTicket V (fun _ s => ∀ y, V.mem y (s 0) →
      ((∃ a, V.atPair (s 1) y a ∧ V.mem a (s 2)) ∧
       (∃ b, V.atPair (s 3) y b ∧ V.mem b (s 4))) → V.mem y (s 5)) := by
    repeat' first | apply relativeTicket.inside | apply relativeTicket.imp |
      apply relativeTicket.both | apply relativeTicket.output | apply relativeTicket.mem
  have k := c₀.allRows t
  have o := c₀.base
  have e := (innerEmbedding.ofFull o.arrow o.source o.target).read rule
    (push K (push r (push D (push u (push C (V.env L)))))) (by
      rintro (_|_|_|_|_|l')
      · exact o.small
      · exact c₀.lowMap k k r₀.1
      · exact c₀.lowSubset i.sub
      · exact c₀.lowMap k k s₁.1
      · exact c₀.lowSubset j₀.sub
      exact c₀.lowSubset sub)
  refine ⟨L,⟨t,sub,e.mp (fun y h z => (l _).mpr ⟨h,z⟩) _ k.hit
    ⟨⟨_,r₀.2,i.hit⟩,⟨_,s₁.2,j₀.hit⟩⟩⟩,?_,?_⟩
  · intro y b
    obtain ⟨_,v,w⟩ := ((l _).mp b).2.1
    rwa [map_at r₀.1 v]
  intro y b
  obtain ⟨_,v,w⟩ := ((l _).mp b).2.2
  rwa [map_at s₁.1 v]

-- Generalizes the corresponding B2FiberJoint arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.trim (i : fiberIndex V I K f a D) (j₀ : fiberIndex V I K f b C)
    (r₀ : fiberChange V f a b K K r) (e : ∀ y, V.mem y D → V.mem (V.app r y) C) :
    ∃ u, fiberChange V f a b D C u := by
  obtain ⟨u,t,z⟩ := chartRestrict r₀.1 i.sub (fun _ y => y)
  have s' : V.Map u D C := ⟨t.1,fun _ w => ⟨by rw [z _ w]; exact e _ w,(t.2 _ w).2⟩⟩
  have b' : V.sub u r := by
    intro w m
    obtain ⟨x,k,rfl⟩ := t.1 _ m
    rw [z _ k]
    exact (r₀.1.2 _ (i.sub _ k)).2
  have h := c₀.base
  have k := c₀.allRows i.label
  have v := c₀.lowMap k k r₀.1
  have l := c₀.lowMap i j₀ s'
  have inc := (h.arrow.sub_iff h.source h.target l v).mpr b'
  have j := elementary_literal_map_image h.arrow h.source h.target
    (c₀.lowSubset i.sub) (c₀.lowSubset j₀.sub) l s'
  have m := elementary_literal_map_image h.arrow h.source h.target h.small h.small v r₀.1
  have g := (j.2 _ i.hit).2
  have eq := (map_at m (show V.atPair (V.app f r) a _ from inc _ g)).symm.trans (map_at m r₀.2)
  exact ⟨u,s',by rwa [← eq]⟩

include c₀ in
theorem rowQuotient.joint (i : fiberIndex V I K f a D) (k : fiberIndex V I K f b C) :
    ∃ t L u v, fiberIndex V I K f t L ∧ fiberChange V f t a L D u ∧
      fiberChange V f t b L C v := by
  obtain ⟨t,r,s',z,w,q,b₁,b₂⟩ := c₀.projections i.label k.label
  obtain ⟨r',u⟩ := c₀.project z i.label w b₁
  obtain ⟨s₀,v⟩ := c₀.project z k.label q b₂
  obtain ⟨L,m,h₁,h₂⟩ := c₀.preimages z i k u v
  obtain ⟨l,g⟩ := c₀.trim m i u h₁
  obtain ⟨l',g'⟩ := c₀.trim m k v h₂
  exact ⟨_,_,_,_,m,g,g'⟩


end IU13B2.Dyadic.InternalTree.Loom
