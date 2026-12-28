import LoomMaster
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment

def Observe (V : ZFCModel.{0}) (base B f q n : V.obj) :=
  ∃ z, V.mem z B ∧ V.atPair f z n ∧ StemCode.Probe V base q z

def Encode (V : ZFCModel.{0}) (base B f q x : V.obj) :=
  ∀ n, V.mem n x ↔ Observe V base B f q n

def CodeCuts (V : ZFCModel.{0}) (U : V.obj) :=
  (∀ B f q, V.mem B U → V.mem f U → V.mem q U →
    ∃ x, V.mem x U ∧ ∀ n, V.mem n x ↔ V.mem n V.omega ∧ Observe V V.empty B f q n) ∧
  (∀ Q X B f, V.mem Q U → V.mem X U → V.mem B U → V.mem f U →
    ∃ j, V.mem j U ∧ V.Rel Q X j (Encode V V.empty B f)) ∧
  (∀ π f R, V.mem π U → V.mem f U → V.mem R U → Grid V π →
    ∃ r, V.mem r U ∧ V.mem r (C V) ∧ Written V π f R r)

theorem dObserve (V : ZFCModel.{0}) (base B f q n : Nat) :
    V.D (fun s => Observe V (s base) (s B) (s f) (s q) (s n)) := by
  unfold Observe
  repeat first | apply StemCode.dProbe | apply ZFCModel.D.some | apply ZFCModel.D.both |
                 apply ZFCModel.D.atom | apply ZFCModel.D.atPair

theorem regular_codes (h : Universe V k d H) (ω : V.mem V.omega H) : CodeCuts V H := by
  refine ⟨?_,?_,?_⟩
  · intro B f q _ _ _
    obtain ⟨_,a⟩ := V.cut V.omega (push V.empty (push B (push f (V.env q))))
      (fun e => Observe V (e 1) (e 2) (e 3) (e 4) (e 0)) (dObserve V 1 2 3 4 0)
    exact ⟨_,h.subset ω (fun _ i => ((a _).mp i).1),a⟩
  · intro Q X B f q x _ _
    obtain ⟨_,t⟩ := V.cartesian Q X
    obtain ⟨_,a⟩ := V.relate Q X (push V.empty (push B (V.env f)))
      (fun e => Encode V (e 2) (e 3) (e 4) (e 0) (e 1)) (by
        unfold Encode
        apply ZFCModel.D.every
        apply ZFCModel.D.iff
        · apply ZFCModel.D.atom
        apply dObserve)
    exact ⟨_,h.subset (small_product h q x t) (fun _ i => (t _).mpr (a.1 _ i)),a⟩
  intro π f R _ _ _ p
  obtain ⟨r,m,w⟩ := write_real p f R
  exact ⟨_,h.subset ω ((V.laws.power_spec _ _).mp m),m,w⟩

theorem probe_bank (o : Operations V U) (c : CountOps V U) (s : SmallIn V U S)
    (w : Words V T) : ∃ B, SmallIn V U B ∧ Probes V S T B := by
  obtain ⟨D,d,h⟩ := o.finiteSets o.omega c.1.count
  obtain ⟨A,a,k⟩ := o.product o.omega d
  obtain ⟨B,b,l⟩ := o.product s.1 a
  have y := c.2.2.1 _ _ c.1 d h
  have m := c.2.1 _ _ _ c.1 y a k
  refine ⟨_,c.2.1 _ _ _ s m b l,?_⟩
  intro x n u i j e
  obtain ⟨_,g,q⟩ := (w _).mp e
  have t := (h _).mpr ⟨down q (small g),finite_of_le (sub_bound q) g⟩
  exact (l _).mpr ⟨_,_,i,(k _).mpr ⟨_,_,j,t,rfl⟩,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
