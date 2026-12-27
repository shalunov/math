import DyaInterface
/-! IU11121's atomic forcing predicate records positive evidence. Double
negation records the corresponding dense decision, even if the prefix does
not yet cover the finite list. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}



variable {A : Stock V} {N u a b p r : V.obj}

theorem atomic_edge (h : EdgeName A N) (ha : V.mem a A.Q) (hb : V.mem b A.Q)
    (label : Checked V (pres V).carrier (V.ordered a b) u) (hp : Valid V p) :
    InName (first V) p u N ↔ Edge V V.omega (C V) p (V.ordered a b) := by
  obtain ⟨X,w,e⟩ := h
  constructor
  · rintro ⟨v,⟨q,l,m⟩,t⟩
    obtain ⟨_,z,_,d,j⟩ := e.1 _ _ m
    have eq := reflect (pres V) hp label d ((match_iff (pres V) hp).mpr t)
    rw [eq]
    exact j.mono l.2.2
  · intro j
    obtain ⟨v,c,m⟩ := e.2.1 _ _ ((product_entry w _ _).mpr ⟨ha,hb⟩) hp j
    exact ⟨v,⟨_,IU11121.Forcing.self hp,m⟩,
      (match_iff (pres V) hp).mp (agree (pres V) hp label c)⟩

def stableMem : IU16410.Formula := .imp (.imp (.mem 0 1) .bot) .bot

theorem stable_iff (V : ZFCModel.{0}) (p u N : V.obj) :
    Forces (first V) (push u (V.env N)) stableMem p ↔
      ∀ q, Refines (first V) q p → ∃ r, Refines (first V) r q ∧ InName (first V) r u N := by
  change (∀ q, Refines (first V) q p →
    (∀ t, Refines (first V) t q → InName (first V) t u N → ∃ r, Refines (first V) r t ∧ False) →
      ∃ r, Refines (first V) r q ∧ False) ↔ _
  constructor
  · intro d q l
    apply Classical.byContradiction
    intro no
    obtain ⟨_,_,e⟩ := d q l (fun r t w => (no ⟨r,t,w⟩).elim)
    exact e
  · intro d q l no
    obtain ⟨r,t,w⟩ := d q l
    obtain ⟨_,_,e⟩ := no r t w
    exact e.elim

theorem Tables.forces (L : Tables A) (h : EdgeName A N) (ha : V.mem a A.Q) (hb : V.mem b A.Q)
    (label : Checked V (pres V).carrier (V.ordered a b) u)
    (key : Prefix V r V.one (slot V p)) (hp : Valid V p) :
    extendsAt V L.D r V.one (V.app L.labelsMap a) (V.app L.labelsMap b) ↔
      Forces (first V) (push u (V.env N)) stableMem p := by
  rw [L.extend key hp ha hb,stable_iff]
  constructor
  · intro d q l
    obtain ⟨t,_,m,rfl,g⟩ := d q (((pres V).edge _ _).mpr l)
    have e := ((pres V).edge _ _).mp m
    exact ⟨t,e,(atomic_edge h ha hb label e.1).mpr g⟩
  · intro d q l
    obtain ⟨t,e,g⟩ := d q (((pres V).edge _ _).mp l)
    exact ⟨t,_,((pres V).edge _ _).mpr e,rfl,(atomic_edge h ha hb label e.1).mp g⟩

theorem Tables.on_triples (L : Tables A) {s t H K : V.obj}
    (a : PairOK A s H) (b : PairOK A t K) (hp : Valid V p)
    (cov : ∀ x, V.mem x K → Has V p x) (key : Prefix V r V.one (slot V p)) :
    extendsAt V L.D r V.one (V.app L.labelsMap (V.ordered s H))
      (V.app L.labelsMap (V.ordered t K)) ↔ Compare V V.omega (C V) p s H t K :=
  (L.extend key hp ((stock_pair A _ _).mpr a) ((stock_pair A _ _).mpr b)).trans
    (exact_when_covered hp cov)

end IU13B2.Dyadic
