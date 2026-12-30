import B2UpperRowsElementary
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

-- Generalizes the corresponding B2CofinalBack arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.predecessor (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (k : fiberIndex V I K f b C) (n : V.Map g₁ C X)
    (s' : V.mem g₁ A) (w : V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b)) :
    ∃ R g, fiberIndex V I K f a R ∧ V.Map g R A ∧ V.mem g A ∧
      fiberValue V p g a = fiberValue V p g₀ a := by
  obtain ⟨Y,y,t,r⟩ := c₀.event i k m n
  obtain ⟨R,v⟩ := V.cut D (push Y (V.env C))
    (fun s => ∃ j, V.mem j (s 2) ∧ V.atPair (s 1) (s 0) j) (by int16410)
  change ∀ x, V.mem x R ↔ V.mem x D ∧ ∃ j, V.mem j C ∧ V.atPair Y x j at v
  have u : V.sub R D := fun _ b => ((v _).mp b).1
  have d : V.sub R K := fun _ b => i.sub _ (u _ b)
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      ∀ z, V.mem z (s 1) → V.atPair (s 2) x z → V.mem x (s 3)) := by
    repeat' first | apply relativeTicket.inside | apply relativeTicket.imp |
      apply relativeTicket.atPair | apply relativeTicket.mem
  have h := c₀.base
  have z := (innerEmbedding.ofFull h.arrow h.source h.target).read rule
    (push D (push C (push Y (V.env R)))) (by
      rintro (_|_|_|l)
      · exact c₀.lowSubset i.sub
      · exact c₀.lowSubset k.sub
      · exact y
      exact c₀.lowSubset d)
  have hit : V.mem a (V.app f R) :=
    z.mp (fun _ l _ e q => (v _).mpr ⟨l,_,e,q⟩) _ i.hit _ k.hit (t.mp w)
  obtain ⟨g,l,e⟩ := chartRestrict m u (fun _ w => w)
  have low : V.mem (twiceUnion V g₁) A := by
    rw [c₀.first] at s' ⊢
    exact rank_union_mem c₀.low c₀.col (rank_union_mem c₀.low c₀.col s')
  have bound : V.Map g R A := by
    refine ⟨l.1,fun x c => ⟨?_,(l.2 _ c).2⟩⟩
    obtain ⟨x',j,j',y'⟩ := (v _).mp c
    rw [e _ c]
    exact h.source _ (h.source _ low _ (twiceUnion.right (n.2 _ j').2)) _
      ((r x j x' j').mp y')
  refine ⟨_,_,⟨i.label,d,hit⟩,bound,?_,c₀.restrict i m l u hit e⟩
  rw [c₀.first] at bound ⊢
  exact returnClosed.rank c₀.low c₀.col (c₀.first ▸ c₀.base.small) (V.pair R g)
    _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) d _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) bound

-- Generalizes the corresponding B2CofinalRange arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.back (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (m : V.mem y L) (w : V.mem x (V.app p y)) :
    ∃ r, V.mem r L ∧ V.app p r = x := by
  obtain ⟨a,D,g,i,t,rfl⟩ := c₀.pull (c₀.target _ (c₀.map.2 _ (inc _ m)).1 _ w)
  obtain ⟨h,b,C,Y,rfl,o,j₀,s,u,r,n⟩ := l.classes.entry m
  obtain ⟨_,e,v⟩ := c₀.base.first _ _ s
  rw [← map_at c₀.base.arrow.1 e] at v
  obtain ⟨R,g',k,m',low,eq⟩ := c₀.predecessor i t
    (show fiberIndex V I K f b C from ⟨j₀,r,(v _ j₀).mp u⟩)
    ⟨n.1,fun _ z => ⟨sub _ (n.2 _ z).1,(n.2 _ z).2⟩⟩ o w
  have d := (c₀.base.unary.2 _ ((V.laws.power_spec _ _).mpr k.sub)).2
  obtain ⟨_,e',w'⟩ := c₀.base.first _ _ d
  rw [← map_at c₀.base.arrow.1 e'] at w'
  exact ⟨_,(l.classes.2 _ low _ k.label).mpr
    ⟨_,_,d,(w' _ k.label).mpr k.hit,k.sub,m'⟩,eq⟩

-- Generalizes the corresponding B2CofinalAgree arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.agree (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (d : fiberConstants V X T K p j)
    (m : V.mem y L) : V.app p y = V.app q y := by
  have h := c₀.quotient d
  obtain ⟨R,r⟩ := V.cut T (push L (push p (V.env q))) (fun s =>
    ∃ x y, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0) ∧ V.atPair (s 3) x y ∧ s 0 ≠ y) (by int16410)
  change ∀ a, V.mem a R ↔ V.mem a T ∧ ∃ x y, V.mem x L ∧ V.atPair p x a ∧ V.atPair q x y ∧ a ≠ y at r
  have enters : ∀ x, V.mem x L → V.app p x ≠ V.app q x → V.mem (V.app p x) R :=
    fun _ u n => (r _).mpr ⟨(h.map.2 _ (inc _ u)).1,_,_,u,(h.map.2 _ (inc _ u)).2,
      (l.map.2 _ u).2,n⟩
  by_contra ne
  have ex := enters _ m ne
  obtain ⟨a,e,w⟩ := V.laws.foundation R (by
    rintro rfl
    exact V.laws.empty_spec _ ex)
  obtain ⟨_,x,b,u,t,s,z⟩ := (r _).mp e
  rw [← map_at h.map t] at w z
  rw [← map_at l.map s] at z
  have same : ∀ i, V.mem i L → V.mem (V.app p i) (V.app p x) → V.app p i = V.app q i := by
    intro i v y'
    by_contra n
    exact w _ y' (enters _ v n)
  apply z
  apply V.laws.ext
  intro b'
  constructor
  · intro y'
    obtain ⟨i,v,rfl⟩ := c₀.back l inc sub u y'
    rw [same i v y']
    exact (l.rule v u).mp ((h.rule (inc _ v) (inc _ u)).mpr y')
  intro y'
  obtain ⟨i,v,rfl⟩ := l.onto _ (c₀.base.target _ (l.map.2 _ u).1 _ y')
  have ap := (h.rule (inc _ v) (inc _ u)).mp ((l.rule v u).mpr y')
  rw [← same i v ap]
  exact ap

-- Generalizes the corresponding B2CofinalConstant arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.constantCompare (d : fiberConstants V X T K p j)
    (i : fiberIndex V I K f a D) (m : V.Map g₀ D X)
    (z : V.mem x X) (eq : ∀ b, V.mem b D → V.app g₀ b = x) :
    fiberValue V p g₀ a = V.app j x := by
  obtain ⟨g,n,v,t⟩ := d.2 x z
  obtain ⟨b,R,u,w,k,r,s'⟩ := c₀.joint i c₀.emptyIndex
  obtain ⟨h,l,e⟩ := IU1796.History.constant_graph R z
  rw [← t,← c₀.reindex k i r l m (fun y d' =>
    (e _ d').trans (eq _ (r.1.2 _ d').1).symm)]
  exact c₀.reindex k c₀.emptyIndex s' l n (fun _ d' => (e _ d').trans (v _ (s'.1.2 _ d').1).symm)

-- Generalizes the corresponding B2CofinalDiagonal arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.diagonalAgree (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (d : fiberConstants V X T K p j)
    (m : V.mem x A) : V.app j x = V.app f x := by
  obtain ⟨s',h,g,_,n,t,w,o,rfl⟩ := l.diagonal _ _ (c₀.base.arrow.1.2 _ m).2
  have hit := c₀.constantCompare d (c₀.allRows h)
    (show V.Map g K X from ⟨n.1,fun _ z => ⟨sub _ (n.2 _ z).1,(n.2 _ z).2⟩⟩)
    (sub _ m) (fun _ v => map_at n (t _ v))
  exact hit.symm.trans ((c₀.agree l inc sub d (pair_domain l.map o).1).trans (map_at l.map o))

include c₀ in
theorem rowQuotient.grows (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (d : fiberConstants V X T K p j) :
    V.sub B T := by
  intro y z
  obtain ⟨x,i,rfl⟩ := l.onto _ z
  rw [← c₀.agree l inc sub d i]
  exact (c₀.map.2 _ (inc _ i)).1

-- Generalizes the corresponding B2CofinalLiteral arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.literal (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (s' : V.mem g₀ A) :
    ∃ x, V.atPair (V.app f g₀) a x := by
  have r : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      ∃ y, V.atPair (s 1) x y) := by
    apply relativeTicket.inside
    apply relativeTicket.outExists
  have z := c₀.base
  exact ((innerEmbedding.ofFull z.arrow z.source z.target).read r
    (push D (V.env g₀)) (by rintro (_|_); exact c₀.lowSubset i.sub; exact s')).mp
      (fun _ v => ⟨_,(m.2 _ v).2⟩) _ i.hit

include c₀ in
theorem rowQuotient.literalMem (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (s' : V.mem g₀ A) (e : V.atPair (V.app f g₀) a x)
    (k : fiberIndex V I K f b C) (n : V.Map g₁ C X) (t : V.mem g₁ A)
    (e' : V.atPair (V.app f g₁) b y) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b) ↔ V.mem x y := by
  obtain ⟨R,l,v,u⟩ := c₀.event i k m n
  have r : relativeTicket V (fun _ s => ∀ i x, V.atPair (s 0) i x →
      ∀ j y, V.atPair (s 1) j y → V.mem i (s 2) → V.mem j (s 3) →
      (V.atPair (s 4) i j ↔ V.mem x y)) := by
    repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.imp |
      apply relativeTicket.iff | apply relativeTicket.atPair | apply relativeTicket.mem
  have z := c₀.base
  have rule := (innerEmbedding.ofFull z.arrow z.source z.target).read r
    (push g₀ (push g₁ (push D (push C (V.env R))))) (by
      rintro (_|_|_|_|_)
      · exact s'
      · exact t
      · exact c₀.lowSubset i.sub
      · exact c₀.lowSubset k.sub
      exact l)
  refine v.trans (rule.mp ?_ _ _ e _ _ e' i.hit k.hit)
  intro i' x' d₁ j' y' d₂ h b'
  exact (u _ _ h b').trans (by rw [map_at m d₁,map_at n d₂])


end IU13B2.Dyadic.InternalTree.Loom
