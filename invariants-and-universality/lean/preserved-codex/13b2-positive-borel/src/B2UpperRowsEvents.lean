import B2UpperRowsQuotient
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

-- Generalizes the corresponding B2FiberRows arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.rep (k : fiberIndex V I K f a D) (m : V.Map g₀ D X) :
    V.mem (V.ordered g₀ a) W := by
  have d := (c₀.base.unary.2 _ ((V.laws.power_spec _ _).mpr k.sub)).2
  obtain ⟨y,e,w⟩ := c₀.base.first _ _ d
  rw [← map_at c₀.base.arrow.1 e] at w
  exact (c₀.reps.2 _ (c₀.highRow k.sub m) _ k.label).mpr
    ⟨_,_,d,(w _ k.label).mpr k.hit,k.sub,m⟩

include c₀ in
theorem rowQuotient.value (k : fiberIndex V I K f a D) (m : V.Map g₀ D X) :
    V.mem (fiberValue V p g₀ a) T := (c₀.map.2 _ (c₀.rep k m)).1

include c₀ in
theorem rowQuotient.pull (y : V.mem x T) :
    ∃ a D g, fiberIndex V I K f a D ∧ V.Map g D X ∧ fiberValue V p g a = x := by
  obtain ⟨r,m,l⟩ := c₀.onto _ y
  obtain ⟨g,s',D,C,rfl,_,b,u,v,z,t⟩ := c₀.reps.entry m
  obtain ⟨_,e,w⟩ := c₀.base.first _ _ u
  exact ⟨_,_,_,⟨b,z,by rw [map_at c₀.base.arrow.1 e]; exact (w _ b).mp v⟩,t,l⟩

include c₀ in
theorem rowQuotient.allRows (a₁ : V.mem a I) : fiberIndex V I K f a K :=
  ⟨a₁,fun _ m => m,c₀.base.cover _ a₁⟩

include c₀ in
theorem rowQuotient.binary (i : fiberIndex V I K f a D) (j₀ : fiberIndex V I K f b C)
    (m : V.Map g₀ D X) (n : V.Map g₁ C X) (z₀ : V.sub R Z)
    (w : ShortBinaryTest V g₀ g₁ R false) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b) ↔ V.atPair (V.app f R) a b := by
  have u := (c₀.base.binary.2 _ ((V.laws.power_spec _ _).mpr z₀)).2
  obtain ⟨_,t,h⟩ := c₀.base.second _ _ u
  have e := h _ ((product_entry c₀.base.labels _ _).mpr ⟨i.label,j₀.label⟩)
  rw [← map_at c₀.base.arrow.1 t] at e
  refine (c₀.mem _ _ (c₀.map.2 _ (c₀.rep i m)).2 _ _
    (c₀.map.2 _ (c₀.rep j₀ n)).2).symm.trans ⟨?_,?_⟩
  · rintro ⟨_,_,_,_,Y,L,l,k,v,d,y⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) k
    have eq := V.laws.ext _ _ fun z => (v z).trans (w z).symm
    subst Y
    exact e.mp ((map_at c₀.base.binary d).symm ▸ y)
  exact fun r => ⟨_,_,_,_,_,_,rfl,rfl,w,u,e.mpr r⟩

-- Generalizes the corresponding B2FiberAtoms arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.event (i : fiberIndex V I K f a D) (j₀ : fiberIndex V I K f b C)
    (m : V.Map g₀ D X) (n : V.Map g₁ C X) :
    ∃ R, V.mem R A ∧
      (V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b) ↔ V.atPair (V.app f R) a b) ∧
      ∀ x y, V.mem x D → V.mem y C → (V.atPair R x y ↔ V.mem (V.app g₀ x) (V.app g₁ y)) := by
  obtain ⟨R,s',t⟩ := actual_short_binary_test c₀.base.product
    (f:=g₀) (g:=g₁) ⟨i.sub,LevyGraph.of_map m⟩ ⟨j₀.sub,LevyGraph.of_map n⟩ false
  have u : V.mem R A := by
    rw [c₀.first]
    exact rank_subset_mem c₀.col (c₀.first ▸ c₀.base.pairs) s'
  refine ⟨_,u,c₀.binary i j₀ m n s' t,?_⟩
  intro x y l k
  refine (t _).trans ⟨?_,fun v => ⟨_,_,_,_,(m.2 _ l).2,(n.2 _ k).2,rfl,v⟩⟩
  rintro ⟨_,_,_,_,x',y',e,h⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  rw [map_at m x',map_at n y']
  exact h

include c₀ in
theorem rowQuotient.diagonal (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X)
    (z : V.sub U D)
    (u : ∀ x, V.mem x D → (V.mem x U ↔ V.mem (V.app g₀ x) (V.app g₁ x))) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ a) ↔ V.mem a (V.app f U) := by
  obtain ⟨R,t,b,k⟩ := c₀.event i i m n
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      (V.atPair (s 1) x x ↔ V.mem x (s 2))) := by
    apply relativeTicket.inside
    exact (relativeTicket.atPair _ _ _ _).iff (relativeTicket.mem _ _ _)
  have o := c₀.base
  have e := (innerEmbedding.ofFull o.arrow o.source o.target).read rule
    (push D (push R (V.env U))) (by
      rintro (_|_|l)
      · exact c₀.lowSubset i.sub
      · exact t
      exact c₀.lowSubset (fun _ l => i.sub _ (z _ l)))
  exact b.trans (e.mp (fun x l => (k _ _ l l).trans (u _ l).symm) _ i.hit)

-- Generalizes the corresponding B2FiberSubstitution arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.lowMap (i : fiberIndex V I K f a D) (k : fiberIndex V I K f b C)
    (u₀ : V.Map u D C) : V.mem u A := by
  have s' := c₀.first
  have d := c₀.lowSubset i.sub
  have t := c₀.lowSubset k.sub
  rw [s'] at d t ⊢
  exact rank_map_mem c₀.low c₀.col d t u₀

include c₀ in
theorem rowQuotient.reindex (i : fiberIndex V I K f a D) (k : fiberIndex V I K f b C)
    (u₀ : fiberChange V f a b D C u) (m : V.Map g₀ D X) (n : V.Map g₁ C X)
    (e : ∀ x, V.mem x D → V.app g₀ x = V.app g₁ (V.app u x)) :
    fiberValue V p g₀ a = fiberValue V p g₁ b := by
  have o := c₀.base
  apply V.laws.ext
  intro z
  have eq (l : V.mem z T) :
      V.mem z (fiberValue V p g₀ a) ↔ V.mem z (fiberValue V p g₁ b) := by
    obtain ⟨t',L',d,j',q,rfl⟩ := c₀.pull l
    obtain ⟨R,t,w,x⟩ := c₀.event j' i q m
    obtain ⟨S,s',y,r⟩ := c₀.event j' k q n
    have rule : relativeTicket V (fun _ s => ∀ h, V.mem h (s 0) →
        ∀ j l, V.atPair (s 1) j l → (V.atPair (s 2) h j ↔ V.atPair (s 3) h l)) := by
      apply relativeTicket.inside
      apply relativeTicket.eachEdge
      exact (relativeTicket.atPair _ _ _ _).iff (relativeTicket.atPair _ _ _ _)
    have step := (innerEmbedding.ofFull o.arrow o.source o.target).read rule
      (push L' (push u (push R (V.env S)))) (by
        rintro (_|_|_|l')
        · exact c₀.lowSubset j'.sub
        · exact c₀.lowMap i k u₀.1
        · exact t
        exact s')
    have act : ∀ h, V.mem h L' → ∀ j l, V.atPair u j l → (V.atPair R h j ↔ V.atPair S h l) := by
      intro h y j l b'
      obtain ⟨u',v'⟩ := pair_domain u₀.1 b'
      rw [x _ _ y u',r _ _ y v',e _ u',map_at u₀.1 b']
    exact w.trans ((step.mp act _ j'.hit _ _ u₀.2).trans y.symm)
  exact ⟨fun l => (eq (c₀.target _ (c₀.value i m) _ l)).mp l,
    fun l => (eq (c₀.target _ (c₀.value k n) _ l)).mpr l⟩

-- Generalizes the corresponding B2FiberHit arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.identity (i : fiberIndex V I K f a D)
    (l : V.sub C D) (h : V.mem a (V.app f C)) :
    ∃ u, fiberChange V f a a C D u ∧ ∀ x, V.mem x C → V.app u x = x := by
  obtain ⟨R,r⟩ := V.relate C D (V.env D) (fun s => s 1 = s 0) (by int16410)
  change V.Rel C D R (fun x y => y = x) at r
  obtain ⟨g,m,v⟩ := select r (fun _ z => ⟨_,l _ z,rfl⟩)
  have k : fiberIndex V I K f a C := ⟨i.label,fun _ e => i.sub _ (l _ e),h⟩
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) → V.atPair (s 1) x x) :=
    relativeTicket.inside _ (relativeTicket.atPair _ _ _ _)
  have b := c₀.base
  have q := (innerEmbedding.ofFull b.arrow b.source b.target).read rule
    (push C (V.env g)) (by rintro (_|_); exact c₀.lowSubset k.sub; exact c₀.lowMap k i m)
  refine ⟨g,⟨m,q.mp ?_ _ h⟩,v⟩
  change ∀ x, V.mem x C → V.atPair g x x
  intro x w
  have l' := (m.2 _ w).2
  rwa [v _ w] at l'

include c₀ in
theorem rowQuotient.restrict (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (n : V.Map g₁ C X) (l : V.sub C D) (h : V.mem a (V.app f C))
    (e : ∀ x, V.mem x C → V.app g₁ x = V.app g₀ x) :
    fiberValue V p g₁ a = fiberValue V p g₀ a := by
  obtain ⟨u,b,t⟩ := c₀.identity i l h
  have k : fiberIndex V I K f a C := ⟨i.label,fun _ w => i.sub _ (l _ w),h⟩
  exact c₀.reindex k i b n m (fun x w => by rw [t x w,e x w])

-- Generalizes the corresponding B2FiberEquality arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.singleton (m : V.Map g₀ D X) :
    ∃ g, V.Map g D X ∧ ∀ x, V.mem x D → V.app g x = V.pair (V.app g₀ x) (V.app g₀ x) := by
  obtain ⟨R,k⟩ := V.relate D X (V.env g₀) (fun s =>
    ∃ y, V.atPair (s 2) (s 0) y ∧ s 1 = V.pair y y) (by int16410)
  change V.Rel D X R (fun x z => ∃ y, V.atPair g₀ x y ∧ z = V.pair y y) at k
  obtain ⟨g,l,b⟩ := select k (fun x w => by
    have y := (m.2 _ w).1
    have z := c₀.stock.pair y y
    exact ⟨_,z,_,(m.2 _ w).2,rfl⟩)
  refine ⟨g,l,fun x w => ?_⟩
  obtain ⟨y,d,e⟩ := b _ w
  rwa [map_at m d]

include c₀ in
theorem rowQuotient.memHit (i : fiberIndex V I K f a D) (m : V.Map g₀ D X)
    (n : V.Map g₁ D X) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ a) ↔
      fiberHit V f a D (fun x => V.mem (V.app g₀ x) (V.app g₁ x)) := by
  obtain ⟨R,t,_,k⟩ := c₀.event i i m n
  obtain ⟨B,d⟩ := V.cut D (V.env R) (fun s => V.atPair (s 1) (s 0) (s 0)) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x D ∧ V.atPair R x x at d
  have b : V.sub B D := fun _ l => ((d _).mp l).1
  have w x (l : V.mem x D) := (d x).trans ((and_iff_right l).trans (k _ _ l l))
  exact (c₀.diagonal i m n b w).trans (fiberHit.cell b w).symm

include c₀ in
theorem rowQuotient.eqHit (i : fiberIndex V I K f a D) (m : V.Map g₀ D X)
    (n : V.Map g₁ D X) :
    fiberValue V p g₀ a = fiberValue V p g₁ a ↔
      fiberHit V f a D (fun x => V.app g₀ x = V.app g₁ x) := by
  constructor
  · intro e
    obtain ⟨g,q,t⟩ := c₀.singleton n
    have l : V.mem (fiberValue V p g₁ a) (fiberValue V p g a) := by
      apply (c₀.memHit i n q).mpr
      refine ⟨D,fun _ w => w,i.hit,?_⟩
      intro x b
      dsimp only
      rw [t _ b,V.laws.pair_spec]
      exact ⟨fun _ => .inl rfl,fun _ => b⟩
    rw [← e] at l
    obtain ⟨S,z,u,d⟩ := (c₀.memHit i m q).mp l
    refine ⟨_,z,u,fun x w => (d _ w).trans ?_⟩
    dsimp only
    rw [t _ w,V.laws.pair_spec]
    exact ⟨fun a => a.elim id id,Or.inl⟩
  rintro ⟨R,v,w,t⟩
  obtain ⟨g,b,c⟩ := chartRestrict m v (fun _ z => z)
  exact (c₀.restrict i m b v w c).symm.trans
    (c₀.restrict i n b v w (fun _ z => (c _ z).trans ((t _ (v _ z)).mp z)))


end IU13B2.Dyadic.InternalTree.Loom
