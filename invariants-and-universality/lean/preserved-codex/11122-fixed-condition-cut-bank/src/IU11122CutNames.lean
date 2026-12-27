import IU11122Rich
import IU11121Model

/-! Internally enumerated rational codes and the definable forcing family
for one checked membership query. No choice of a generic enters these sets. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 2600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
variable {V : ZFCModel.{0}} {Q x b μ D C E p r q τ a d n f u e : V.obj}

/-- All internal ordered pairs of positive naturals. Proportional pairs are
allowed to repeat the same rational. -/
def RatioCodes (V : ZFCModel.{0}) (Q f : V.obj) : Prop :=
  (∀ q, V.mem q Q ↔ PosRat V.toSets q) ∧ V.Map f V.omega Q ∧ V.Onto f V.omega Q

theorem ratio_codes (V : ZFCModel.{0}) : ∃ Q f, RatioCodes V Q f := by
  obtain ⟨P,hP⟩ := V.cartesian V.omega V.omega
  obtain ⟨Q,hQ⟩ := V.cut P (push V.omega (V.env V.empty)) (fun s =>
    ∃ a b, (V.mem a (s 1) ∧ V.mem b (s 1) ∧ b ≠ s 2 ∧ s 0 = V.ordered a b) ∧ a ≠ s 2)
    (by int16410)
  have h (q) : V.mem q Q ↔ PosRat V.toSets q := by
    refine (hQ q).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨a,b,⟨ma,mb,_,e⟩,_⟩ := h
    exact (hP _).mpr ⟨a,b,ma,mb,e⟩
  have sub : V.sub Q P := fun q m => ((hQ q).mp m).1
  have small := ZFCModel.trans (sub_bound sub) (V.omega_square hP)
  have ho : V.mem V.one V.omega := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  have ne : V.one ≠ V.empty := by
    intro w
    have t : V.mem V.empty V.one := (V.mem_succ _ _).mpr (.inr rfl)
    exact V.laws.empty_spec _ (w ▸ t)
  have hn : V.mem (V.ordered V.one V.one) Q :=
    (h _).mpr ⟨_,_,⟨ho,ho,ne,rfl⟩,ne⟩
  obtain ⟨f,m,o⟩ := onto_of_small small ⟨_,hn⟩
  exact ⟨Q,f,h,m,o⟩

theorem RatioCodes.hits (h : RatioCodes V Q f) (hc : Cut V.toSets a)
    (hq : V.mem q a) : ∃ n, V.mem n V.omega ∧ V.app f n = q :=
  h.2.2 _ ((h.1 _).mpr (hc.2.1 q hq).1)

def Step (V : ZFCModel.{0}) (C E p τ q r : V.obj) : Prop :=
  V.atPair E r p ∧ ∃ a, Checked V C q a ∧
    Interpret V E (push a (V.env τ)) (.mem 0 1) r

theorem dStep (V : ZFCModel.{0}) (C E p τ q r : Nat) :
    V.D (fun s => Step V (s C) (s E) (s p) (s τ) (s q) (s r)) := by
  unfold Step
  refine (D.atPair V E r p).both (D.some ((dChecked V (C+1) (q+1) 0).both ?_))
  exact dInterpret V (.mem 0 1) (E+1) (r+1) (fun | 0 => 0 | _ => τ+1)

def Family (V : ZFCModel.{0}) (C E p τ q D : V.obj) : Prop :=
  ∀ r, V.mem r D ↔ V.mem r C ∧ Step V C E p τ q r

theorem dFamily (V : ZFCModel.{0}) (C E p τ q N : Nat) :
    V.D (fun s => Family V (s C) (s E) (s p) (s τ) (s q) (s N)) := by
  unfold Family
  apply D.every
  exact (D.atom V 0 (N+1)).iff ((D.atom V 0 (C+1)).both
    (dStep V (C+1) (E+1) (p+1) (τ+1) (q+1) 0))

theorem family_exists (V : ZFCModel.{0}) (C E p τ q : V.obj) :
    ∃ D, Family V C E p τ q D :=
  V.cut C (push C (push E (push p (push τ (V.env q)))))
    (fun s => Step V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0)) (dStep V 1 2 3 4 5 0)

variable {R : Forcing.Order V.toSets} (A : Presentation R) {G : Set V.obj}

theorem propagate (h : Interpret V A.edges (push a (V.env τ)) (.mem 0 1) r)
    (le : Forcing.Refines R d r) :
    Interpret V A.edges (push a (V.env τ)) (.mem 0 1) d :=
  (interpret_iff A _ _ le.1).mpr (monotone R _ _ ((interpret_iff A _ _ le.2.1).mp h) le)

theorem checked_unique (g : Generic R G) (ha : Checked V A.carrier q a)
    (hu : Checked V A.carrier q u) : g.name a = g.name u :=
  (check_eq A g ha).symm.trans (check_eq A g hu)

theorem family_truth (hD : Family V A.carrier A.edges p τ q D)
    (g : Generic R G) (gp : p ∈ G) :
    (∃ r ∈ G, V.mem r D) ↔ (extension A g).mem (check A g q) (g.name τ) := by
  constructor
  · rintro ⟨r,gr,hr⟩
    obtain ⟨_,_,a,ha,t⟩ := (hD _).mp hr
    rw [check_eq A g ha]
    exact (satisfaction A g (.mem 0 1) (push a (V.env τ))).mpr ⟨r,gr,t⟩
  · intro h
    obtain ⟨a,ha⟩ := labels_total V A.carrier q
    rw [check_eq A g ha] at h
    obtain ⟨r,gr,t⟩ := (satisfaction A g (.mem 0 1) (push a (V.env τ))).mp h
    obtain ⟨d,gd,dr,dp⟩ := g.directed _ gr _ gp
    exact ⟨d,gd,(hD d).mpr ⟨(A.valid _).mpr dr.1,(A.edge _ _).mpr dp,a,ha,
      propagate A t dr⟩⟩

variable {pr : Probability V.toSets x b μ}
    (B : Presentation (randomOrder V.laws pr))

theorem family_down (hD : Family V B.carrier B.edges p τ q D) : Down V b μ D := by
  intro r hr
  obtain ⟨v,h,a,ha,t⟩ := (hD r).mp hr
  have vr := (B.valid r).mp v
  refine ⟨vr,?_⟩
  intro d vd l
  have dr : Forcing.Refines (randomOrder V.laws pr) d r := ⟨vd,vr,l⟩
  exact (hD _).mpr ⟨(B.valid _).mpr vd,(B.edge _ _).mpr (dr.trans ((B.edge _ _).mp h)),
    a,ha,propagate B t dr⟩

theorem family_below (hD : Family V B.carrier B.edges p τ q D) (hd : V.mem d D) :
    Stronger V.toSets μ d p :=
  ((B.edge d p).mp ((hD d).mp hd).2.1).2.2

theorem represented_truth (hD : Family V B.carrier B.edges p τ q D)
    (he : Representative V b μ V.empty p D e)
    (g : Generic (randomOrder V.laws pr) G) (gp : p ∈ G) :
    e ∈ G ↔ (extension B g).mem (check B g q) (g.name τ) :=
  (generic_iff pr (family_down B hD) he g).trans (family_truth B hD g gp)

end IU11122
