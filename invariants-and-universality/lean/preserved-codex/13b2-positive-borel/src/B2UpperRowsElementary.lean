import B2UpperRowsConnectives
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

-- Generalizes the corresponding B2FiberSyntax arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.truthSyntax (i : fiberIndex V I K f a D) (m : V.Map g₀ D U) :
    (∃ R S, V.sub R D ∧ V.atPair f R S ∧ V.mem a S ∧
        ∀ x, V.mem x D → (V.mem x R ↔ ∃ y, V.atPair g₀ x y ∧ V.mem y Y)) ↔
      fiberTruth V f a D g₀ Y := by
  have o := c₀.base.arrow.1
  constructor
  · rintro ⟨R,S,r,t,b,w⟩
    refine ⟨R,r,by rwa [map_at o t],?_⟩
    intro x u
    refine (w _ u).trans ⟨?_,fun e => ⟨_,(m.2 _ u).2,e⟩⟩
    rintro ⟨y,c,y'⟩
    exact (map_at m c).symm ▸ y'
  rintro ⟨R,r,b,w⟩
  refine ⟨R,_,r,(o.2 _ (c₀.lowSubset (fun _ z => i.sub _ (r _ z)))).2,b,?_⟩
  intro x u
  refine (w _ u).trans ⟨fun e => ⟨_,(m.2 _ u).2,e⟩,?_⟩
  rintro ⟨y,c,y'⟩
  exact (map_at m c).symm ▸ y'

-- Generalizes the corresponding B2FiberInterpret arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.syntaxIff (u : codes V n X U) :
    fiberSyntax V n X T U I K f p Y Y' ↔ fiberHolds V n X T U I K f p Y Y' := by
  constructor
  · intro h a D g t k l
    have h' := h a D g t k.label k.sub
      ⟨_,(c₀.base.arrow.1.2 _ (c₀.lowSubset k.sub)).2,k.hit⟩ l.1 l.2.1
    refine (c₀.truthSyntax k l.1).symm.trans (h' ?_)
    intro i iw
    obtain ⟨r,m,e⟩ := l.2.2 _ iw
    refine ⟨r,m.1,?_,_,_,rfl,(c₀.map.2 _ (c₀.rep k m.1)).2,?_⟩
    · intro x a
      have b := l.1.2 _ a
      exact ⟨_,_,b.2,(((u _).mp b.1).2 _ iw).2,
        by rw [← m.2 _ a]; exact (m.1.2 _ a).2⟩
    change V.atPair t i (fiberValue V p r a)
    rw [e]
    exact (l.2.1.2 _ iw).2
  intro h a D g t m q hc e l s'
  obtain ⟨z,b,c⟩ := hc
  have k : fiberIndex V I K f a D := ⟨m,q,by rwa [map_at c₀.base.arrow.1 b]⟩
  refine (c₀.truthSyntax k e).trans (h _ _ _ _ k ⟨e,l,?_⟩)
  intro i iw
  obtain ⟨r,d,w,_,_,rfl,p',t'⟩ := s' _ iw
  refine ⟨r,⟨d,?_⟩,(map_at c₀.map p').trans (map_at l t').symm⟩
  intro x a
  obtain ⟨y,z,c',d',e'⟩ := w _ a
  rw [map_at e c',map_at d e',map_at ((u _).mp (pair_domain e c').2) d']

include c₀ in
theorem rowQuotient.relation (u : codes V n X U) (U' : V.obj) :
    ∃ R, V.Rel (V.power U) (V.power U') R (fiberHolds V n X T U I K f p) := by
  obtain ⟨R,w⟩ := V.relate (V.power U) (V.power U')
    (push n (push X (push T (push U (push I (push K (push f (V.env p))))))))
    (fun s => fiberSyntax V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) (s 1))
    (by unfold fiberSyntax; sets16410)
  change V.Rel (V.power U) (V.power U') R (fiberSyntax V n X T U I K f p) at w
  exact ⟨R,w.1,fun _ _ a b => (w.2 _ _ a b).trans (c₀.syntaxIff u)⟩

-- Generalizes the corresponding B2FiberClosed arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.closed (u : codes V n X U) (v : codes V n T U')
    (r : V.Rel (V.power U) (V.power U') R (fiberHolds V n X T U I K f p)) :
    IU13B1.Large.Closed V n X T U U' R := by
  constructor
  · intro i j iw jw D E' k
    refine (fiberHolds.graph r).mpr ⟨?_,?_,c₀.atoms v iw jw k⟩
    · rcases k with ⟨a,_⟩|⟨a,_⟩ <;> exact fun _ m => ((a _).mp m).1
    rcases k with ⟨_,a⟩|⟨_,a⟩ <;> exact fun _ m => ((a _).mp m).1
  · intro D E' z P Q l t
    exact (fiberHolds.graph r).mpr ⟨fun _ b => ((l _).mp b).1,fun _ b => ((t _).mp b).1,
      c₀.neg v ((fiberHolds.graph r).mp z).2.2 l t⟩
  · intro D E' P Q z w L R' a b
    obtain ⟨k,d,h⟩ := (fiberHolds.graph r).mp z
    exact (fiberHolds.graph r).mpr ⟨fun _ l => k _ ((a _).mp l).1,fun _ l => d _ ((b _).mp l).1,
      c₀.conjunction h ((fiberHolds.graph r).mp w).2.2 a b⟩
  intro i iw D E' z P Q l t
  refine (fiberHolds.graph r).mpr ⟨?_,?_,c₀.existential u iw ((fiberHolds.graph r).mp z).2.2 l t⟩
  · intro x m
    obtain ⟨_,_,w⟩ := (l _).mp m
    exact (u _).mpr w.1
  intro x m
  obtain ⟨_,_,w⟩ := (t _).mp m
  exact (v _).mpr w.1

-- Generalizes the corresponding B2FiberConstants arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.emptyIndex : fiberIndex V I K f V.empty K :=
  c₀.allRows ((c₀.labels _).mpr ⟨⟨_,V.laws.infinity.1.1,LevyGraph.of_map (blankWord V ℓ)⟩,
    fun _ _ _ z => (V.laws.empty_spec _ z).elim⟩)

include c₀ in
theorem rowQuotient.extract {L₀ : V.obj → Prop} (i : fiberIndex V I K f a D)
    (t : fiberHit V f a D L₀) : ∃ x, V.mem x D ∧ L₀ x := by
  obtain ⟨R,s',k,d⟩ := t
  have o := c₀.base
  have test : relativeTicket V (fun _ s => ∃ x, V.mem x (s 0) ∧ x = x) :=
    relativeTicket.hit _ (relativeTicket.eq _ _ _)
  have m := c₀.lowSubset (D:=R) (fun _ a => i.sub _ (s' _ a))
  have h := (innerEmbedding.ofFull o.arrow o.source o.target).read test (V.env R) (fun _ => m)
  obtain ⟨x,r,_⟩ := h.mpr ⟨_,k,rfl⟩
  exact ⟨_,s' _ r,(d _ (s' _ r)).mp r⟩

include c₀ in
theorem rowQuotient.constants : ∃ j, fiberConstants V X T K p j := by
  obtain ⟨R,r⟩ := V.relate X T (push K (push X (push V.empty (V.env p)))) (fun s =>
    ∃ g, V.Map g (s 2) (s 3) ∧ (∀ i, V.mem i (s 2) → V.atPair g i (s 0)) ∧
      ∃ w, w = V.ordered g (s 4) ∧ V.atPair (s 5) w (s 1)) (by sets16410)
  change V.Rel X T R (fun x y => ∃ g, V.Map g K X ∧
    (∀ i, V.mem i K → V.atPair g i x) ∧ ∃ w, w = V.ordered g V.empty ∧ V.atPair p w y) at r
  obtain ⟨j,m,c⟩ := select r (fun x a => by
    obtain ⟨g,d,t⟩ := IU1796.History.constant_graph K a
    have l := c₀.map.2 _ (c₀.rep c₀.emptyIndex d)
    exact ⟨_,l.1,g,d,fun i z => by rw [← t _ z]; exact (d.2 _ z).2,_,rfl,l.2⟩)
  refine ⟨j,m,?_⟩
  intro x a
  obtain ⟨g,d,e,_,rfl,k⟩ := c _ a
  exact ⟨_,d,fun _ w => map_at d (e _ w),map_at c₀.map k⟩

-- Generalizes the corresponding B2FiberElementary arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.elementary (d : fiberConstants V X T K p j) :
    Elementary V X T j := by
  have l := c₀.emptyIndex
  refine ⟨d.1,?_,?_⟩
  · intro x y a b e
    obtain ⟨s,m,u,k⟩ := d.2 _ a
    obtain ⟨t,n,v,h⟩ := d.2 _ b
    obtain ⟨i,r,z⟩ := c₀.extract l ((c₀.eqHit l m n).mp ((k.trans e).trans h.symm))
    exact (u _ r).symm.trans (z.trans (v _ r))
  intro n _ U U' u v Y Y' test s t a b z
  obtain ⟨R,w⟩ := c₀.relation u U'
  have read := ((fiberHolds.graph w).mp (test _ (c₀.closed u v w))).2.2
  obtain ⟨g,m,e⟩ := IU1796.History.constant_graph K a
  have r : fiberTuple V n X T U p V.empty K g t := by
    refine ⟨m,(v _).mp b,?_⟩
    intro i iw
    obtain ⟨h,l',y,eq⟩ := d.2 _ (((u _).mp a).2 _ iw).1
    exact ⟨_,⟨l',fun _ x => by rw [y _ x,e _ x]⟩,eq.trans (z _ iw).symm⟩
  refine Iff.trans ?_ (read _ _ _ _ l r)
  constructor
  · intro x
    refine ⟨K,fun _ h => h,l.hit,?_⟩
    intro i t'
    exact ⟨fun _ => by change V.mem (V.app g i) Y; rwa [e _ t'],fun _ => t'⟩
  intro h
  obtain ⟨i,t',y⟩ := c₀.extract l h
  exact e _ t' ▸ y

include c₀ in
theorem rowQuotient.quotient (d : fiberConstants V X T K p j) :
    subtreeQuotient V X T j I K E F W p := by
  refine ⟨c₀.reps,c₀.map,c₀.onto,?_,?_⟩
  · exact c₀.mem
  intro x y b
  have a := (pair_domain d.1 b).1
  obtain ⟨g,m,z,w⟩ := d.2 _ a
  have l := c₀.emptyIndex
  refine ⟨_,l.label,_,c₀.highRow l.sub m,m,?_,_,?_,rfl⟩
  · intro i iw
    rw [← z _ iw]
    exact (m.2 _ iw).2
  rw [← map_at d.1 b,← w]
  exact (c₀.map.2 _ (c₀.rep l m)).2


end IU13B2.Dyadic.InternalTree.Loom
