import StemRead
/-! One internal total decoder to relations. Arbitrary reals need not
describe rosters. Every encoded roster is returned literally. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {Q T π f d D R r : V.obj}

def Output (V : ZFCModel.{0}) (o zero C₀ T π f r U : V.obj) :=
  ∀ z, V.mem z U ↔ V.mem z T ∧
    ∃ i q, z = V.ordered i q ∧ Read V o zero C₀ π f r i q

def Decoder (V : ZFCModel.{0}) (Q π f d : V.obj) :=
  (∃ T, V.Product V.omega Q T ∧ V.Map d (C V) (V.power T)) ∧
    ∀ r, V.mem r (C V) →
      V.Rel V.omega Q (V.app d r) (Read V V.omega V.empty (C V) π f r)

theorem output_rel (t : V.Product V.omega Q T) (h : Output V V.omega V.empty (C V) T π f r R) :
    V.Rel V.omega Q R (Read V V.omega V.empty (C V) π f r) := by
  refine ⟨fun z hz => (t z).mp ((h _).mp hz).1,?_⟩
  intro i q hi hq
  constructor
  · intro a
    obtain ⟨_,x,y,e,b⟩ := (h _).mp a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact b
  · exact fun a => (h _).mpr ⟨(product_entry t _ _).mpr ⟨hi,hq⟩,_,_,rfl,a⟩

theorem decoder_exists (V : ZFCModel.{0}) (Q π f : V.obj) : ∃ d, Decoder V Q π f d := by
  obtain ⟨T,t⟩ := V.cartesian V.omega Q
  obtain ⟨U,u⟩ := V.relate (C V) (V.power T)
    (push V.omega (push V.empty (push (C V) (push T (push π (V.env f))))))
    (fun s => Output V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold Output
        repeat first | apply dRead | apply D.orderedEq | apply D.atom | apply D.both | apply D.iff | apply D.every | apply D.some)
  change V.Rel (C V) (V.power T) U (Output V V.omega V.empty (C V) T π f) at u
  obtain ⟨d,m,h⟩ := select u (fun r _ => by
    obtain ⟨R,a⟩ := V.cut T
      (push V.omega (push V.empty (push (C V) (push π (push f (V.env r))))))
      (fun s => ∃ i q, s 0 = V.ordered i q ∧ Read V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) i q)
      (by repeat first | apply dRead | apply D.orderedEq | apply D.both | apply D.some)
    exact ⟨R,(V.laws.power_spec _ _).mpr (fun _ b => ((a _).mp b).1),a⟩)
  exact ⟨d,⟨T,t,m⟩,fun _ hr => output_rel t (h _ hr)⟩

theorem recover_roster (p : Book V Q π f) (a : Decoder V Q π f d)
    (s : V.sub D Q) (l : Roster V D R) (hr : V.mem r (C V)) (w : Written V π f R r) :
    V.app d r = R := by
  have y := a.2 _ hr
  have eq (i q) (hi : V.mem i V.omega) (hq : V.mem q Q) :
      V.atPair (V.app d r) i q ↔ V.atPair R i q :=
    (y.2 _ _ hi hq).trans (read_entry p s l w hi hq)
  apply V.laws.ext
  intro z
  constructor
  · intro hz
    obtain ⟨i,q,hi,hq,rfl⟩ := y.1 _ hz
    exact (eq _ _ hi hq).mp hz
  · intro hz
    obtain ⟨i,q,hi,hq,rfl⟩ := (l.pairs s).1 _ hz
    exact (eq _ _ hi hq).mpr hz

end IU13B2.Dyadic.StemCode
