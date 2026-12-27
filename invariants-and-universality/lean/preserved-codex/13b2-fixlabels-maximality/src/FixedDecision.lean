import FixedRecord
/-! First choose a condition inside the given filter. The downward
statement is syntactic forcing and survives every stronger condition. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

variable {A : Stock V} {G : Set V.obj} {N π f d r D R a b p : V.obj}

def Decision (A : Stock V) (N d r D R a : V.obj) :=
  Valid V a ∧ Forces (first V) (params A N d r D R) assertion a ∧
    Interpret V (pres V).edges (params A N d r D R) assertion a

theorem decision_of_forces (ha : Valid V a)
    (h : Forces (first V) (params A N d r D R) assertion a) :
    Decision A N d r D R a :=
  ⟨ha,h,(interpret_iff (pres V) _ _ ha).mpr h⟩

theorem Decision.mono (h : Decision A N d r D R a) (l : Refines (first V) b a) :
    Decision A N d r D R b :=
  decision_of_forces l.1 (IU11121.Forcing.monotone _ _ _ h.2.1 l)

theorem Decision.read (h : Decision A N d r D R a)
    (g : Generic (first V) G) (ha : a ∈ G) : Evaluated g A N d r D R :=
  (interpreted g A N d r D R).mpr ⟨_,ha,h.2.2⟩

theorem Decision.in_extension (h : Decision A N d r D R a)
    (name : EdgeName A N) (g : Generic (first V) G) (ha : a ∈ G) :
    let e := emb g
    Evaluated g A N d r D R ∧
    MaxByInclusion (refresh A g) (g.name N) (e.j D) ∧
    (∀ x y, (Ext g).atPair (g.name N) x y ↔ Refines (successor A g) x y) ∧
    ∀ x, (successor A g).valid x → ∃ y, (Ext g).mem y (e.j D) ∧
      ∃ z : (Ext g).obj, Refines (successor A g) z x ∧ Refines (successor A g) z y := by
  have u := h.read g ha
  have m : Maximal (refresh A g) (g.name N) ((emb g).j D) := u.2.2.2.2
  refine ⟨u,(successor_maximal A name g _).mp m,edge_valuation A name g,?_⟩
  intro x hx
  obtain ⟨y,hy,c⟩ := m.2 _ hx
  exact ⟨_,hy,(successor_common A name g _ _).mp c⟩

theorem decide_below (g : Generic (first V) G) (hp : p ∈ G)
    {U L : (Ext g).obj} (orig : Original g A π f d r D R U L)
    (l : Roster (Ext g) U L) (h : Maximal (refresh A g) (g.name N) U) :
    ∃ a₀ ∈ G, Refines (first V) a₀ p ∧ Decision A N d r D R a₀ := by
  obtain ⟨a,ha,fact⟩ := (witnessed g _ _ _ _ _ _).mp (current g orig l h)
  obtain ⟨a₀,ha₀,t,u⟩ := g.directed _ hp _ ha
  exact ⟨a₀,ha₀,t,(decision_of_forces (g.valid _ ha) fact).mono u⟩

theorem first_decision (A : Stock V) (name : EdgeName A N) (book : Book V A.Q π f)
    (decoder : Decoder V A.Q π f d) (g : Generic (first V) G) (hp : p ∈ G)
    {U L : (Ext g).obj} (m : MaxByInclusion (refresh A g) (g.name N) U)
    (l : Roster (Ext g) U L) :
    ∃ r D R a₀, Original g A π f d r D R U L ∧ a₀ ∈ G ∧
      Refines (first V) a₀ p ∧ Decision A N d r D R a₀ := by
  have max := (successor_maximal A name g U).mpr m
  obtain ⟨r,D,R,o⟩ := unpack (A := A) g (ground_copy g book decoder max.1.1 l)
  obtain ⟨a₀,h₀,t,w⟩ := decide_below g hp o l max
  exact ⟨r,D,R,a₀,o,h₀,t,w⟩

end IU13B2.Dyadic.FixLabels
