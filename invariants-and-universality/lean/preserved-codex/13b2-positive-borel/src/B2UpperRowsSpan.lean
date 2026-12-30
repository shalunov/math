import B2UpperRowsNames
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

-- Generalizes the corresponding B2CofinalTwo arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.fork (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X) (s' : V.Map g₂ D X)
    (hit : fiberHit V f a D (fun x => V.app g₀ x = V.app g₁ x ∨ V.app g₀ x = V.app g₂ x)) :
    fiberValue V p g₀ a = fiberValue V p g₁ a ∨ fiberValue V p g₀ a = fiberValue V p g₂ a := by
  obtain ⟨C,u,t⟩ := fiberHit.sameCell m n
  obtain ⟨R,v,w⟩ := fiberHit.sameCell m s'
  obtain ⟨Y,y,k,o⟩ := hit
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      V.mem x (s 1) ∨ V.mem x (s 2)) := by
    repeat' first | apply relativeTicket.inside | apply relativeTicket.either | apply relativeTicket.mem
  have z := c₀.base
  have sub' : ∀ r, V.sub r D → V.mem r A := fun _ h => c₀.lowSubset (fun _ b => i.sub _ (h _ b))
  have e := (innerEmbedding.ofFull z.arrow z.source z.target).read rule
    (push Y (push C (V.env R))) (by rintro (_|_|_); exact sub' _ y; exact sub' _ u; exact sub' _ v)
  rw [c₀.eqHit i m n,c₀.eqHit i m s',fiberHit.cell u t,fiberHit.cell v w]
  refine e.mp ?_ _ k
  intro x h
  have d := y _ h
  exact ((o _ d).mp h).imp (t _ d).mpr (w _ d).mpr

-- Generalizes the corresponding B2CofinalCompose arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.replaceRow (i : fiberIndex V I K f a D)
    (k : fiberIndex V I K f b C) (e : fiberChange V f a b D C u) (m : V.Map g₀ C X) :
    ∃ g, V.Map g D X ∧ fiberValue V p g a = fiberValue V p g₀ b ∧
      ∀ x, V.mem x D → V.app g x = V.app g₀ (V.app u x) := by
  obtain ⟨g,n,v⟩ := transportGraph.total m e.1
  have t : ∀ x, V.mem x D → V.app g x = V.app g₀ (V.app u x) := fun x h =>
    map_at n ((v _ _).mpr ⟨_,(e.1.2 _ h).2,(m.2 _ (e.1.2 _ h).1).2⟩)
  exact ⟨_,n,c₀.reindex i k e n m t,t⟩

include c₀ in
theorem rowQuotient.pairBack (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X) (s' : V.Map g₂ D X)
    (eq : ∀ y, V.mem y D → V.app g₂ y = V.pair (V.app g₀ y) (V.app g₁ y))
    (hit : V.mem x (fiberValue V p g₂ a)) :
    x = fiberValue V p g₀ a ∨ x = fiberValue V p g₁ a := by
  obtain ⟨b,C,g,k,d,rfl⟩ := c₀.pull (c₀.target _ (c₀.value i s') _ hit)
  obtain ⟨t,L,u,v,r,w,y⟩ := c₀.joint i k
  obtain ⟨a',ma,ea,ra⟩ := c₀.replaceRow r i w m
  obtain ⟨b',mb,eb,rb⟩ := c₀.replaceRow r i w n
  obtain ⟨c',mc,ec,rc⟩ := c₀.replaceRow r i w s'
  obtain ⟨g',mg,eg,_⟩ := c₀.replaceRow r k y d
  rw [← ec,← eg] at hit
  rw [← eg,← ea,← eb]
  obtain ⟨R,z,h,j₀⟩ := (c₀.memHit r mg mc).mp hit
  refine c₀.fork r mg ma mb ⟨_,z,h,fun x l => (j₀ _ l).trans ?_⟩
  dsimp only
  rw [rc _ l,eq _ (w.1.2 _ l).1,ra _ l,rb _ l]
  exact V.laws.pair_spec _ _ _

-- Generalizes the corresponding B2CofinalPairs arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.pairs (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X) :
    ∃ g, V.Map g D X ∧ (∀ y, V.mem y D → V.app g y = V.pair (V.app g₀ y) (V.app g₁ y)) ∧
      fiberValue V p g a = V.pair (fiberValue V p g₀ a) (fiberValue V p g₁ a) := by
  obtain ⟨R,k⟩ := V.relate D X (push g₀ (V.env g₁)) (fun s =>
    ∃ y z, V.atPair (s 2) (s 0) y ∧ V.atPair (s 3) (s 0) z ∧ s 1 = V.pair y z) (by int16410)
  change V.Rel D X R (fun x v => ∃ y z, V.atPair g₀ x y ∧ V.atPair g₁ x z ∧ v = V.pair y z) at k
  obtain ⟨g,l,b⟩ := select k (fun x w => by
    have y := (m.2 _ w).1
    have z := (n.2 _ w).1
    have e := c₀.stock.pair y z
    exact ⟨_,e,_,_,(m.2 _ w).2,(n.2 _ w).2,rfl⟩)
  have eq : ∀ y, V.mem y D → V.app g y = V.pair (V.app g₀ y) (V.app g₁ y) := by
    intro y w
    obtain ⟨y',z',d,e,o⟩ := b _ w
    rwa [map_at m d,map_at n e]
  refine ⟨_,l,eq,V.laws.ext _ _ fun x => ?_⟩
  rw [V.laws.pair_spec]
  refine ⟨fun v => c₀.pairBack i m n l eq v,?_⟩
  rintro (rfl|rfl)
  · refine (c₀.memHit i m l).mpr ⟨D,fun _ h => h,i.hit,fun x v => iff_of_true v ?_⟩
    dsimp only
    rw [eq x v]
    exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  refine (c₀.memHit i n l).mpr ⟨D,fun _ h => h,i.hit,fun x v => iff_of_true v ?_⟩
  dsimp only
  rw [eq x v]
  exact (V.laws.pair_spec _ _ _).mpr (.inr rfl)

-- Generalizes the corresponding B2CofinalRead arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.pairRead (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X) (h : V.Map g₂ D X)
    (eq : ∀ x, V.mem x D → V.atPair (V.app g₂ x) (V.app g₀ x) (V.app g₁ x)) :
    V.atPair (fiberValue V p g₂ a) (fiberValue V p g₀ a) (fiberValue V p g₁ a) := by
  obtain ⟨u,l,b,e⟩ := c₀.pairs i m m
  obtain ⟨v,r,k,t⟩ := c₀.pairs i m n
  obtain ⟨w,d,c,z⟩ := c₀.pairs i l r
  rw [e,t] at z
  change fiberValue V p w a = V.ordered (fiberValue V p g₀ a) (fiberValue V p g₁ a) at z
  change V.mem (V.ordered (fiberValue V p g₀ a) (fiberValue V p g₁ a)) (fiberValue V p g₂ a)
  rw [← z]
  refine (c₀.memHit i d h).mpr ⟨D,fun _ s' => s',i.hit,fun x y => iff_of_true y ?_⟩
  dsimp only
  rw [c _ y,b _ y,k _ y]
  exact eq _ y

include c₀ in
theorem rowQuotient.highRead (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (span : NominalSpan V A B f I)
    (d : fiberConstants V X T K p j) (i : fiberIndex V I K f a D) (m : V.Map g₀ D X) :
    V.atPair (V.app j g₀) a (fiberValue V p g₀ a) := by
  obtain ⟨u,n,h,k⟩ := c₀.seed l inc sub span i
  have r := c₀.highRow i.sub m
  obtain ⟨v,t,b⟩ := IU1796.History.constant_graph D r
  have e := c₀.pairRead i n m t (by
    intro x y
    rw [b _ y,h _ y]
    exact (m.2 _ y).2)
  rwa [k,c₀.constantCompare d i t r b] at e

-- Generalizes the corresponding B2CofinalSpan arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.span (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (low : NominalSpan V A B f I)
    (d : fiberConstants V X T K p j) : NominalSpan V X T j I := by
  intro y t
  obtain ⟨a,D,g,i,m,rfl⟩ := c₀.pull t
  have h := c₀.highRead l inc sub low d i m
  have dx := sub _ (c₀.lowSubset i.sub)
  have ai : V.mem a T := by
    have z := i.hit
    rw [← c₀.diagonalAgree l inc sub d (c₀.lowSubset i.sub)] at z
    exact c₀.target _ (d.1.2 _ dx).1 _ z
  have x := c₀.highRow i.sub m
  have r : relativeTicket V (fun _ s => ∀ i a, V.atPair (s 0) i a →
      ∀ k b, V.atPair (s 0) k b → i = k → a = b) := by
    repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.imp | apply relativeTicket.eq
  have e := (innerEmbedding.ofFull (c₀.elementary d) c₀.stock.tr c₀.target).read r
    (V.env g) (fun _ => x)
  refine .inr ⟨_,_,x,i.label,ai,h,fun b v => e.mp ?_ _ _ v _ _ h rfl⟩
  intro i' a' u k b' w eq
  subst k
  exact (map_at m u).symm.trans (map_at m w)

-- Generalizes the corresponding B2CofinalImage arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.image (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (h : V.mem A X) (span : NominalSpan V A B f I)
    (d : fiberConstants V X T K p j) : B = V.app j A := by
  have sub := c₀.stock.tr _ h
  apply V.laws.ext
  intro x
  constructor
  · intro w
    obtain ⟨g,a,m,t⟩ := c₀.names l sub span w
    obtain ⟨o,D,i,n⟩ := c₀.testInput l sub m
    obtain ⟨g',k,e⟩ := IU1796.History.constant_graph D h
    rw [← c₀.testValue l inc sub span m t,← c₀.constantCompare d i k h e]
    obtain ⟨g₁,a',D',Y,u,_,_,_,_,_,v⟩ := l.classes.entry m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) u
    refine (c₀.memHit i n k).mpr ⟨_,fun _ z => z,i.hit,fun y y' => iff_of_true y' ?_⟩
    dsimp only
    rw [e _ y']
    exact (v.2 _ (pair_domain v (n.2 _ y').2).1).1
  intro w
  obtain ⟨a,D,g,i,n,rfl⟩ := c₀.pull (c₀.target _ (d.1.2 _ h).1 _ w)
  obtain ⟨g',k,e⟩ := IU1796.History.constant_graph D h
  rw [← c₀.constantCompare d i k h e] at w
  obtain ⟨R,u,t,o⟩ := (c₀.memHit i n k).mp w
  obtain ⟨g₁,m,r⟩ := chartRestrict n u (fun _ z => z)
  have z : V.Map g₁ R A := by
    refine ⟨m.1,fun y b => ⟨?_,(m.2 _ b).2⟩⟩
    rw [r _ b,← e _ (u _ b)]
    exact (o _ (u _ b)).mp b
  have i' : fiberIndex V I K f a R := ⟨i.label,fun _ b => i.sub _ (u _ b),t⟩
  have y : V.mem g₁ A := by
    rw [c₀.first] at z ⊢
    exact returnClosed.rank c₀.low c₀.col (c₀.first ▸ c₀.base.small) (V.pair R g₁)
      _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) i'.sub _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) z
  have l' := c₀.lowPair l i' z y
  rw [← c₀.restrict i n m u t r]
  rw [fiberValue,c₀.agree l inc sub d l']
  exact (l.map.2 _ l').1


end IU13B2.Dyadic.InternalTree.Loom
