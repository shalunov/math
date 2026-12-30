import B2UpperRowsComparison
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

-- Generalizes the corresponding B2CofinalSelection arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.selection (a₁ : V.mem a I) (u : V.mem g₀ A)
    (t : ∃ y, V.atPair (V.app f g₀) a y) :
    ∃ D g, fiberIndex V I K f a D ∧ V.mem g A ∧ V.Map g D A ∧ V.sub (V.app f g) (V.app f g₀) := by
  obtain ⟨D,s'⟩ := V.cut K (V.env g₀) (fun s => ∃ y, V.atPair (s 1) (s 0) y) (by int16410)
  change ∀ x, V.mem x D ↔ V.mem x K ∧ ∃ y, V.atPair g₀ x y at s'
  have k : V.sub D K := fun _ z => ((s' _).mp z).1
  have r : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      (∃ y, V.atPair (s 1) x y) → V.mem x (s 2)) := by
    apply relativeTicket.inside
    exact relativeTicket.imp (relativeTicket.outExists _ _ _) (relativeTicket.mem _ _ _)
  have z := c₀.base
  have el := innerEmbedding.ofFull z.arrow z.source z.target
  have dx := c₀.lowSubset k
  have hit := (el.read r (push K (push g₀ (V.env D))) (by
    rintro (_|_|_); exact z.small; exact u; exact dx)).mp
      (fun _ v h => (s' _).mpr ⟨v,h⟩) _ (z.cover _ a₁) t
  obtain ⟨R,v⟩ := V.relate D A (V.env g₀) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  have low : V.mem (twiceUnion V g₀) A := by
    rw [c₀.first] at u ⊢
    exact rank_union_mem c₀.low c₀.col (rank_union_mem c₀.low c₀.col u)
  obtain ⟨g,m,n⟩ := select v (by
    intro x h
    obtain ⟨y,e⟩ := ((s' _).mp h).2
    exact ⟨_,z.source _ low _ (twiceUnion.right e),e⟩)
  have y : V.mem g A := by
    rw [c₀.first] at m ⊢
    exact returnClosed.rank c₀.low c₀.col (c₀.first ▸ z.small) (V.pair D g)
      _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) k _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) m
  refine ⟨_,_,⟨a₁,k,hit⟩,y,m,(el.read (relativeTicket.sub V 0 1) (push g (V.env g₀))
    (by rintro (_|_); exact y; exact u)).mp ?_⟩
  intro x h
  obtain ⟨i,j₀,rfl⟩ := m.1 _ h
  exact n _ j₀

-- Generalizes the corresponding B2CofinalNames arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.lowPair (l : subtreeQuotient V A B f I K E F L q)
    (i : fiberIndex V I K f a D) (m : V.Map g₀ D A) (low : V.mem g₀ A) :
    V.atPair L g₀ a := by
  have d := (c₀.base.unary.2 _ ((V.laws.power_spec _ _).mpr i.sub)).2
  obtain ⟨_,e,w⟩ := c₀.base.first _ _ d
  rw [← map_at c₀.base.arrow.1 e] at w
  exact (l.classes.2 _ low _ i.label).mpr ⟨_,_,d,(w _ i.label).mpr i.hit,i.sub,m⟩

include c₀ in
theorem rowQuotient.names (l : subtreeQuotient V A B f I K E F L q)
    (ix : V.sub A X) (span : NominalSpan V A B f I) (m : V.mem y B) :
    ∃ g a, V.atPair L g a ∧ V.atPair (V.app f g) a y := by
  have z := c₀.base
  rcases span _ m with ⟨x,h,rfl⟩|⟨g,a,s',i,_,e,u⟩
  · obtain ⟨g,v,t⟩ := IU1796.History.constant_graph K h
    have low : V.mem g A := by
      rw [c₀.first] at v ⊢
      exact returnClosed.rank c₀.low c₀.col (c₀.first ▸ z.small) (V.pair K g)
        _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) (fun _ w => w)
        _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) v
    have r : relativeTicket V (fun _ s => ∀ i, V.mem i (s 0) → V.atPair (s 1) i (s 2)) := by
      apply relativeTicket.inside
      apply relativeTicket.atPair
    refine ⟨_,_,c₀.lowPair l c₀.emptyIndex v low,?_⟩
    exact ((innerEmbedding.ofFull z.arrow z.source z.target).read r
      (push K (push g (V.env x))) (by rintro (_|_|_); exact z.small; exact low; exact h)).mp
        (fun i u => (t i u) ▸ (v.2 i u).2) _ c₀.emptyIndex.hit
  obtain ⟨D,g',k,low,n,sub⟩ := c₀.selection i s' ⟨_,e⟩
  obtain ⟨x,e'⟩ := c₀.literal k (g₀:=g') (by
    exact ⟨n.1,fun _ t => ⟨ix _ (n.2 _ t).1,(n.2 _ t).2⟩⟩) low
  exact ⟨_,_,c₀.lowPair l k n low,u _ (sub _ e') ▸ e'⟩

-- Generalizes the corresponding B2CofinalTests arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.testInput (l : subtreeQuotient V A B f I K E F L q)
    (sub : V.sub A X) (e : V.atPair L g₀ a) :
    V.mem g₀ A ∧ ∃ D, fiberIndex V I K f a D ∧ V.Map g₀ D X := by
  obtain ⟨h,b,D,Y,w,o,r,s',v,u,n⟩ := l.classes.entry e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) w
  obtain ⟨_,d,t⟩ := c₀.base.first _ _ s'
  rw [← map_at c₀.base.arrow.1 d] at t
  exact ⟨o,_,⟨r,u,(t _ r).mp v⟩,n.1,fun _ z => ⟨sub _ (n.2 _ z).1,(n.2 _ z).2⟩⟩

include c₀ in
theorem rowQuotient.testMem (l : subtreeQuotient V A B f I K E F L q)
    (sub : V.sub A X) (e : V.atPair L g₀ a) (v : V.atPair (V.app f g₀) a x)
    (d : V.atPair L g₁ b) (t : V.atPair (V.app f g₁) b y) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b) ↔ V.mem x y := by
  obtain ⟨o,_,i,m⟩ := c₀.testInput l sub e
  obtain ⟨r,_,k,n⟩ := c₀.testInput l sub d
  exact c₀.literalMem i m o v k n r t

-- Generalizes the corresponding B2CofinalIdentity arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.testValue (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (span : NominalSpan V A B f I)
    (e : V.atPair L g₀ a) (v : V.atPair (V.app f g₀) a x) :
    fiberValue V p g₀ a = x := by
  obtain ⟨R,r⟩ := V.cut T (push L (push p (V.env f))) (fun s =>
    ∃ g a h x w, w = V.ordered g a ∧ V.atPair (s 1) g a ∧ V.atPair (s 2) w (s 0) ∧
      V.atPair (s 3) g h ∧ V.atPair h a x ∧ s 0 ≠ x) (by int16410)
  change ∀ y, V.mem y R ↔ V.mem y T ∧ ∃ g a h x w, w = V.ordered g a ∧ V.atPair L g a ∧ V.atPair p w y ∧
      V.atPair f g h ∧ V.atPair h a x ∧ y ≠ x at r
  have enters : ∀ g i y, V.atPair L g i → V.atPair (V.app f g) i y →
      fiberValue V p g i ≠ y → V.mem (fiberValue V p g i) R := by
    intro g i y m n u
    have k := c₀.map.2 _ (inc _ m)
    exact (r _).mpr ⟨k.1,_,_,_,_,_,rfl,m,k.2,(c₀.base.arrow.1.2 _ (c₀.testInput l sub m).1).2,n,u⟩
  by_contra ne
  have ex := enters _ _ _ e v ne
  obtain ⟨b,o,w⟩ := V.laws.foundation R (by rintro rfl; exact V.laws.empty_spec _ ex)
  obtain ⟨_,g,i,h,y,_,rfl,m,n,hf,t,u⟩ := (r _).mp o
  rw [← map_at c₀.base.arrow.1 hf] at t
  have eq : fiberValue V p g i = b := map_at c₀.map n
  rw [← eq] at w u
  have same : ∀ g' i' y', V.atPair L g' i' → V.atPair (V.app f g') i' y' →
      V.mem (fiberValue V p g' i') (fiberValue V p g i) → fiberValue V p g' i' = y' := by
    intro g' i' y' e' v' z
    by_contra ne'
    exact w _ z (enters _ _ _ e' v' ne')
  apply u
  apply V.laws.ext
  intro z
  constructor
  · intro mz
    obtain ⟨a',aL,rfl⟩ := c₀.back l inc sub m mz
    obtain ⟨g',i',_,_,rfl,_,_,_,_,_,_⟩ := l.classes.entry aL
    obtain ⟨s',D,k,d⟩ := c₀.testInput l sub (show V.atPair L g' i' from aL)
    obtain ⟨y',v'⟩ := c₀.literal k d s'
    have yz := (c₀.testMem l sub aL v' m t).mp mz
    change V.mem (fiberValue V p g' i') y
    rw [same g' i' y' aL v' mz]
    exact yz
  intro mz
  have tr := c₀.base.target
  have oo := tr _ (c₀.base.arrow.1.2 _ (c₀.testInput l sub m).1).1 _ t
  have u₀ := tr _ oo (V.pair i y) ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have yB := tr _ (tr _ u₀ _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _ mz
  obtain ⟨g',i',e',v'⟩ := c₀.names l sub span yB
  have yz := (c₀.testMem l sub e' v' m t).mpr mz
  rw [← same g' i' z e' v' yz]
  exact yz

-- Generalizes the corresponding B2CofinalSeed arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.seed (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (span : NominalSpan V A B f I)
    (i : fiberIndex V I K f a D) :
    ∃ u, V.Map u D X ∧ (∀ x, V.mem x D → V.app u x = x) ∧ fiberValue V p u a = a := by
  obtain ⟨u,r,t⟩ := c₀.identity i (C:=D) (fun _ e => e) i.hit
  have d := c₀.lowSubset i.sub
  have low : V.mem u A := by
    rw [c₀.first] at d ⊢
    exact rank_map_mem c₀.low c₀.col d d r.1
  have m : V.Map u D A := ⟨r.1.1,fun _ z =>
    ⟨c₀.base.source _ d _ (r.1.2 _ z).1,(r.1.2 _ z).2⟩⟩
  exact ⟨_,⟨m.1,fun _ h => ⟨sub _ (m.2 _ h).1,(m.2 _ h).2⟩⟩,t,
    c₀.testValue l inc sub span (c₀.lowPair l i m low) r.2⟩


end IU13B2.Dyadic.InternalTree.Loom
