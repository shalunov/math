import B2UpperRowsSeed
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

-- Generalizes the corresponding B2FiberDecision arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.negative (i : fiberIndex V I K f a D) (m : V.Map g₀ D U)
    (d : minus V U Y Y') : fiberTruth V f a D g₀ Y' ↔ ¬ fiberTruth V f a D g₀ Y := by
  obtain ⟨C,u,r⟩ := fiberTruth.cell m Y
  obtain ⟨B',v,s'⟩ := fiberTruth.cell m Y'
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      (V.mem x (s 1) ↔ ¬V.mem x (s 2))) :=
    relativeTicket.inside _ ((relativeTicket.mem _ _ _).iff (relativeTicket.mem _ _ _).neg)
  have o := c₀.base
  have e := (innerEmbedding.ofFull o.arrow o.source o.target).read rule
    (push D (push B' (V.env C))) (by
      rintro (_|_|l)
      · exact c₀.lowSubset i.sub
      · exact c₀.lowSubset (fun _ h => i.sub _ (v _ h))
      exact c₀.lowSubset (fun _ h => i.sub _ (u _ h)))
  have l : ∀ x, V.mem x D → (V.mem x B' ↔ ¬V.mem x C) := by
    intro x h
    rw [s' _ h,d,and_iff_right (m.2 _ h).1,r _ h]
  exact (fiberHit.cell v s').trans ((e.mp l _ i.hit).trans (not_congr (fiberHit.cell u r).symm))

include c₀ in
theorem rowQuotient.meet (i : fiberIndex V I K f a D) (m : V.Map g₀ D U)
    (d : IU13B1.Large.meet V Y Y' L) : fiberTruth V f a D g₀ L ↔
      fiberTruth V f a D g₀ Y ∧ fiberTruth V f a D g₀ Y' := by
  obtain ⟨C,u,r⟩ := fiberTruth.cell m Y
  obtain ⟨B',v,s'⟩ := fiberTruth.cell m Y'
  obtain ⟨L',z,t⟩ := fiberTruth.cell m L
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      (V.mem x (s 1) ↔ V.mem x (s 2) ∧ V.mem x (s 3))) := by
    repeat' first | apply relativeTicket.inside | apply relativeTicket.iff |
      apply relativeTicket.both | apply relativeTicket.mem
  have o := c₀.base
  have e := (innerEmbedding.ofFull o.arrow o.source o.target).read rule
    (push D (push L' (push C (V.env B')))) (by
      rintro (_|_|_|l)
      · exact c₀.lowSubset i.sub
      · exact c₀.lowSubset (fun _ h => i.sub _ (z _ h))
      · exact c₀.lowSubset (fun _ h => i.sub _ (u _ h))
      exact c₀.lowSubset (fun _ h => i.sub _ (v _ h)))
  have l : ∀ x, V.mem x D → (V.mem x L' ↔ V.mem x C ∧ V.mem x B') := by
    intro x h
    rw [t _ h,d,r _ h,s' _ h]
  exact (fiberHit.cell z t).trans ((e.mp l _ i.hit).trans
    (and_congr (fiberHit.cell u r).symm (fiberHit.cell v s').symm))

-- Generalizes the corresponding B2FiberProjectionTruth arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.implication (i : fiberIndex V I K f a D)
    (k : fiberIndex V I K f b C) (u₀ : fiberChange V f a b D C u)
    (n : V.Map g₁ C U)
    (t : fiberTruth V f a D g₀ Y)
    (l : ∀ x, V.mem x D → V.mem (V.app g₀ x) Y → V.mem (V.app g₁ (V.app u x)) Y') :
    fiberTruth V f b C g₁ Y' := by
  obtain ⟨R,s',w,t'⟩ := t
  obtain ⟨B',v,r⟩ := fiberTruth.cell n Y'
  have rule : relativeTicket V (fun _ s => ∀ x y, V.atPair (s 0) x y →
      V.mem x (s 1) → V.mem y (s 2)) := by
    apply relativeTicket.eachEdge
    exact (relativeTicket.mem _ _ _).imp (relativeTicket.mem _ _ _)
  have o := c₀.base
  have e := (innerEmbedding.ofFull o.arrow o.source o.target).read rule
    (push u (push R (V.env B'))) (by
      rintro (_|_|l')
      · exact c₀.lowMap i k u₀.1
      · exact c₀.lowSubset (fun _ h => i.sub _ (s' _ h))
      exact c₀.lowSubset (fun _ h => k.sub _ (v _ h)))
  apply (fiberHit.cell v r).mpr
  apply e.mp _ _ _ u₀.2 w
  change ∀ x y, V.atPair u x y → V.mem x R → V.mem y B'
  intro x y xy xr
  apply (r _ (pair_domain u₀.1 xy).2).mpr
  rw [← map_at u₀.1 xy]
  exact l _ (s' _ xr) ((t' _ (s' _ xr)).mp xr)

-- Generalizes the corresponding B2FiberPredicates arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.atoms (v : codes V n T U')
    (i₀ : V.mem i n) (j₀ : V.mem j n)
    (e : atom V U Y i j True ∧ atom V U' Y' i j True ∨
      atom V U Y i j False ∧ atom V U' Y' i j False) :
    fiberHolds V n X T U I K f p Y Y' := by
  intro a D g t k l
  obtain ⟨g₁,m,b⟩ := l.2.2 _ i₀
  obtain ⟨g₂,r,c⟩ := l.2.2 _ j₀
  have w := (v _).mpr l.2.1
  rcases e with ⟨z,d⟩|⟨z,d⟩
  · have y := (c₀.eqHit k m.1 r.1).symm
    rw [b,c] at y
    rw [d]
    simp only [w, true_and,not_true_eq_false,false_and,or_false]
    refine Iff.trans (fiberHit.congr ?_) y
    intro x h
    rw [z,m.2 _ h,r.2 _ h]
    simp only [(l.1.2 _ h).1, true_and,not_true_eq_false,false_and,or_false]
  have y := (c₀.memHit k m.1 r.1).symm
  rw [b,c] at y
  rw [d]
  simp only [w,true_and,not_false_eq_true,false_and,false_or]
  refine Iff.trans (fiberHit.congr ?_) y
  intro x h
  rw [z,m.2 _ h,r.2 _ h]
  simp only [(l.1.2 _ h).1,true_and,not_false_eq_true,false_and,false_or]

include c₀ in
theorem rowQuotient.neg (v : codes V n T U') (h : fiberHolds V n X T U I K f p Y Y')
    (l : minus V U Y L) (r : minus V U' Y' L') : fiberHolds V n X T U I K f p L L' := by
  intro a D g t i k
  rw [c₀.negative i k.1 l,h _ _ _ _ i k,r,and_iff_right ((v _).mpr k.2.1)]

include c₀ in
theorem rowQuotient.conjunction (h : fiberHolds V n X T U I K f p Y Y')
    (q : fiberHolds V n X T U I K f p L L')
    (l : IU13B1.Large.meet V Y L R) (r : IU13B1.Large.meet V Y' L' R') : fiberHolds V n X T U I K f p R R' := by
  intro a D g t i k
  rw [c₀.meet i k.1 l,h _ _ _ _ i k,q _ _ _ _ i k,r]

-- Generalizes the corresponding B2FiberForward arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.forward (u : codes V n X U) (i₀ : V.mem i n)
    (h : fiberHolds V n X T U I K f p Y Y')
    (q : IU13B1.Large.project V n X Y i L) (z : IU13B1.Large.project V n T Y' i L')
    (k : fiberIndex V I K f a D) (l : fiberTuple V n X T U p a D g₀ t₀)
    (b₀ : fiberTruth V f a D g₀ L) : V.mem t₀ L' := by
  obtain ⟨g,m,e⟩ := fiberAlter.witness u l.1 q
  obtain ⟨v,r⟩ := fiberRow.make u m i₀
  obtain ⟨w,c,eq⟩ := fiberUpdate l.2.1 i₀ (c₀.value k r.1)
  refine (z _).mpr ⟨w,(h _ _ _ _ k ⟨m,c.2.1,?_⟩).mp ?_,c⟩
  · intro j j₀
    by_cases s' : j = i
    · subst j
      exact ⟨_,r,eq.symm⟩
    obtain ⟨t,tm,act⟩ := l.2.2 _ j₀
    refine ⟨t,⟨tm.1,fun _ d => (tm.2 _ d).trans ((e _ d).1.2.2 _ j₀ s')⟩,
      act.trans (c.2.2 _ j₀ s')⟩
  exact (fiberHit.congr (fun _ d => (e _ d).2)).mp b₀

-- Generalizes the corresponding B2FiberReverse arguments to arbitrary row-closed X.
include c₀ in
theorem rowQuotient.existential (u : codes V n X U) (i₀ : V.mem i n)
    (h : fiberHolds V n X T U I K f p Y Y')
    (q : IU13B1.Large.project V n X Y i L) (z : IU13B1.Large.project V n T Y' i L') :
    fiberHolds V n X T U I K f p L L' := by
  intro a D g t k l
  refine ⟨c₀.forward u i₀ h q z k l,?_⟩
  intro y
  obtain ⟨t',b,act⟩ := (z _).mp y
  obtain ⟨s',N,w,m,n',eq⟩ := c₀.pull (act.2.1.2 _ i₀).1
  obtain ⟨a',C,r,d,j',r',d'⟩ := c₀.joint k m
  obtain ⟨g',v,e⟩ := fiberAlter.update u i₀ l.1 r'.1 d'.1 n'
  have rep : fiberTuple V n X T U p a' C g' t' := by
    refine ⟨v,act.2.1,?_⟩
    intro j jw
    obtain ⟨hj,hv⟩ := fiberRow.make u v jw
    refine ⟨_,hv,?_⟩
    by_cases yes : j = i
    · subst j
      exact (c₀.reindex j' m d' hv.1 n' (fun _ x => (hv.2 _ x).trans (e _ x).2)).trans eq
    obtain ⟨h₀,m₀,w₀⟩ := l.2.2 _ jw
    refine (c₀.reindex j' k r' hv.1 m₀.1 ?_).trans (w₀.trans (act.2.2 _ jw yes))
    intro x a₁
    rw [hv.2 _ a₁,m₀.2 _ (r'.1.2 _ a₁).1]
    exact ((e _ a₁).1.2.2 _ jw yes).symm
  have w' := (h _ _ _ _ j' rep).mpr b
  exact c₀.implication j' k r' l.1 w' (fun _ a b => (q _).mpr ⟨_,b,(e _ a).1⟩)


end IU13B2.Dyadic.InternalTree.Loom
