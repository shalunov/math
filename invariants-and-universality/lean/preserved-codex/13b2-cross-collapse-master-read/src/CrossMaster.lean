import CrossSlices
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

variable {p b x y : M.obj} (g : Generic (first M) G) {Y : Set (Ext g).obj}

theorem joint_generic (k : Generic (successor A g) Y) : Generic (tripleOrder A) (joint A g Y) := by
  obtain ⟨P⟩ := triple_presentation A
  apply meets_generic P
  refine ⟨fun _ u => (P.valid _).mpr u.1,?_,?_,?_,fun _ d => meet_joint g k P d⟩
  · obtain ⟨y,hy⟩ := k.nonempty
    obtain ⟨a,ha,rfl⟩ := ((emb g).members A.Q _).mp (k.valid _ hy)
    obtain ⟨p,hp,u⟩ := on_hand g ha
    exact ⟨_,u,_,_,rfl,hp,hy⟩
  · exact fun _ _ h _ l => joint_up g k h ((P.edge _ _).mp l)
  · intro t u ht hu
    obtain ⟨z,hz,r,w⟩ := joint_directed g k ht hu
    exact ⟨z,hz,(P.edge _ _).mpr r,(P.edge _ _).mpr w⟩

theorem joint_trace (e : Inclusion M V) (B : Stock V) (h : Generic (first V) H)
    (tr : Trace e G H) {Z : Set (Ext h).obj} (u : Triple A x) :
    e.j x ∈ joint B h Z ↔ x ∈ joint A g (induced (A := A) e g h Z) := by
  obtain ⟨p,a,hp,ha,c,rfl⟩ := u
  have d := triple_up e B (triple_simple.mpr ⟨hp,ha,c⟩)
  rw [e.ordered] at d ⊢
  rw [joint_iff h d,joint_iff g (triple_simple.mpr ⟨hp,ha,c⟩),tr p hp,induced_iff e g h ha]

/-- The first-coordinate union and the unchanged second condition. The tree
interface is local to the chosen first generic, and only transfers packets. -/
theorem master {U : V.obj} (c : Copy M V U) (w : WellFounded V.mem) (B : Stock V)
    (name : EdgeName A N) (start : Triple A (M.ordered p a)) :
    let e := c.inclusion
    ∃ f G b, FirstTrace.CandidateWalk e p f ∧ p ∈ G ∧ FirstTrace.Induces e G f b ∧
      IU11121.Forcing.Refines (tripleOrder B) (V.ordered b (e.j a)) (e.j (M.ordered p a)) ∧
      ∃ g : Generic (first M) G, PacketReflection e A B N g →
      ∀ {H : Set V.obj} (h : Generic (first V) H), b ∈ H →
      ∀ {Z : Set (Ext h).obj} (_k : Generic (successor B h) Z), (emb h).j (e.j a) ∈ Z →
        Generic (successor A g) (induced (A := A) e g h Z) ∧
        Generic (tripleOrder B) (joint B h Z) ∧
        ∃ Y, Generic (tripleOrder A) Y ∧ M.ordered p a ∈ Y ∧
          ∀ x, Triple A x → (e.j x ∈ joint B h Z ↔ x ∈ Y) := by
  intro e
  let _ : Countable M.obj := c.countable w
  obtain ⟨hp,ha,_⟩ := triple_simple.mp start
  obtain ⟨f,G,b,walk,g,l,t,r⟩ := FirstTrace.collapse_master e hp c.small c.transitive
    ((c.range_eq _).mpr ⟨_,rfl⟩)
  refine ⟨f,G,b,walk,l,t,?_,g,?_⟩
  · have d := triple_up e B start
    rw [e.ordered] at d ⊢
    have ok := lower_hand d r
    exact ⟨ok,d,(step_simple _ _ _ _ _).mpr ⟨r.2.2,
      ((step_simple _ _ _ _ _).mp ((tripleOrder B).refl _ ok)).2⟩⟩
  · intro reflect H h hb Z k v
    have tr : Trace e G H := t.trace h hb
    have small := induced_generic e B g h name tr reflect k ha v
    exact ⟨small,joint_generic h k,_,joint_generic g small,
      (joint_iff g start).mpr ⟨l,(induced_iff e g h ha).mpr v⟩,fun _ hx => joint_trace g e B h tr hx⟩

end IU13B2.Dyadic.Cross
