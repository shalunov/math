import DyaCompatible
/-! Positive support versus density of positive support below a prefix.
Only the latter is used as the forced-comparison table. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}



variable {G : Set V.obj} {a b p q s H t K : V.obj}

def Decides (V : ZFCModel.{0}) (L o c p a b : V.obj) :=
  ∀ r, V.atPair L r p → ∃ h z, V.atPair L h r ∧ z = V.ordered a b ∧ Edge V o c h z

noncomputable abbrev ForcesEdge (V : ZFCModel.{0}) :=
  Decides V (pres V).edges V.omega (C V)

theorem dDecides (V : ZFCModel.{0}) (l o c p a b : Nat) :
    V.D (fun s => Decides V (s l) (s o) (s c) (s p) (s a) (s b)) := by
  unfold Decides
  repeat first | apply dEdge | apply D.atPair | apply D.orderedEq | apply D.both | apply D.some
               | apply D.imp | apply D.every

theorem Edge.mono (e : Edge V V.omega (C V) p a) (l : V.sub p q) :
    Edge V V.omega (C V) q a := by
  obtain ⟨x,y,s,H,t,K,h,i,j,w⟩ := e
  exact ⟨x,y,s,H,t,K,h,i,j,w.mono l⟩

theorem of_support (e : Edge V V.omega (C V) p (V.ordered a b)) :
    ForcesEdge V p a b := by
  intro r h
  have l := ((pres V).edge _ _).mp h
  exact ⟨r,_,((pres V).edge _ _).mpr (IU11121.Forcing.self l.1),rfl,e.mono l.2.2⟩

theorem lower_decision (d : ForcesEdge V p a b) (l : Refines (first V) q p) :
    ForcesEdge V q a b := by
  intro r h
  exact d r (((pres V).edge _ _).mpr ((((pres V).edge _ _).mp h).trans l))

theorem exact_when_covered (hp : Valid V p) (cov : ∀ x, V.mem x K → Has V p x) :
    ForcesEdge V p (V.ordered s H) (V.ordered t K) ↔ Compare V V.omega (C V) p s H t K := by
  constructor
  · intro d
    obtain ⟨r,_,l,rfl,w⟩ := d p (((pres V).edge _ _).mpr (IU11121.Forcing.self hp))
    obtain ⟨v,_,sub⟩ := ((pres V).edge _ _).mp l
    obtain ⟨a,b,h⟩ := (edge_pair _ _ _ _ _ _ _ _).mp w
    refine ⟨a,b,?_⟩
    intro x hx
    obtain ⟨y,e⟩ := cov _ hx
    obtain ⟨z,k,u,g⟩ := h _ hx
    have val : Valid V r := v
    have eq := val.2.1 x y z (sub _ e) u
    subst y
    exact ⟨z,k,e,g⟩
  · exact fun e => of_support ((edge_pair _ _ _ _ _ _ _ _).mpr e)

theorem realized (g : Generic (first V) G) (hp : p ∈ G) (d : ForcesEdge V p a b) :
    ∃ r ∈ G, Edge V V.omega (C V) r (V.ordered a b) := by
  obtain ⟨B,h⟩ := V.cut (pres V).carrier (push V.omega (push (C V) (V.env (V.ordered a b))))
    (fun s => Edge V (s 1) (s 2) (s 0) (s 3)) (by apply dEdge)
  obtain ⟨q,hq,e|no⟩ := g.ground B
  · exact ⟨q,hq,((h _).mp e).2⟩
  obtain ⟨r,_,l,u⟩ := g.directed _ hp _ hq
  obtain ⟨v,_,m,rfl,w⟩ := d r (((pres V).edge _ _).mpr l)
  have j := ((pres V).edge _ _).mp m
  exact (no _ (j.trans u) ((h _).mpr ⟨((pres V).valid _).mpr j.1,w⟩)).elim

theorem generic_decisions (A : Stock V) (g : Generic (first V) G)
    (ha : V.mem a A.Q) (hb : V.mem b A.Q) :
    (successor A g).below (ck g a) (ck g b) ↔ ∃ p ∈ G, ForcesEdge V p a b := by
  apply (compare_at A g ha hb).trans
  exact ⟨fun ⟨p,h,e⟩ => ⟨p,h,of_support e⟩,fun ⟨_,h,d⟩ => realized g h d⟩

end IU13B2.Dyadic
