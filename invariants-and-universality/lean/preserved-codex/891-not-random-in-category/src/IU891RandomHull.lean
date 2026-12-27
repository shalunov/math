import IU892BothArms
import IU892NullEnvelope
import IU892DPasteCodes
import IU892DPairFinal

/-! A real name for the complement of an internal countable union
of closed sets. Each mark denotes containment of an entire basic
cylinder in an open row. Repetitions in either enumeration are allowed. -/
open IU.SmallTests IU.SmallTests.DMeasure IU.SmallTests.Paste
noncomputable section
namespace IU891.Timed.RandomBank
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600
variable {X : Type u} [L.Structure X] {α : Type v}
variable {w c J W f B b a t H F P n i μ x y A Y d e G : X}

def Reads (J W c w y a : X) : Prop :=
  ∀ x, x ∈ₘ a ↔ x ∈ₘ c ∧ ∀ i, i ∈ₘ w →
    ∃ k j s, PairAt J k i j ∧ Marked y k ∧ Get W j s ∧ Sub s x

theorem readsD (J W c w y a : α) :
    D (fun v : α → X => Reads (v J) (v W) (v c) (v w) (v y) (v a)) := by
  unfold Reads
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom
  apply D.all; apply D.imp; apply D.atom; apply D.ex; apply D.ex; apply D.ex
  apply D.conj; apply dPairAt; apply D.conj; apply dMarked
  apply D.conj; apply D.Get; apply D.sub

theorem Reads.unique (Z : ZF X) (r : Reads J W c w y a) (s : Reads J W c w y b) : a = b :=
  Z.ext fun x => (r x).trans (s x).symm

theorem name_exhaustion (Z : ZF X) (hc : CantorSpace c w)
    (hJ : ListsPairs J w) (hW : ListsWords W w)
    (hf : Graph f w) (un : SeqUnion B f w) (diff : DiffSet a c B)
    (closed : ∀ i b, Get f i b → Closed b c w) :
    ∃ y, y ∈ₘ c ∧ Reads J W c w y a := by
  obtain ⟨y,hy,mark⟩ := marked_real Z hc
    (fun v => ∃ i j s b, PairAt (v (param J)) (v arg) i j ∧ Get (v (param W)) j s ∧
      Get (v (param f)) i b ∧ ∀ x, x ∈ₘ v (param c) → Sub s x → ¬ x ∈ₘ b)
    (by
      apply D.ex; apply D.ex; apply D.ex; apply D.ex
      apply D.conj; apply dPairAt; apply D.conj; apply D.Get; apply D.conj; apply D.Get
      apply D.all; apply D.imp; apply D.atom; apply D.imp; apply D.sub
      apply D.neg; apply D.atom)
  change ∀ k, k ∈ₘ w → (Marked y k ↔ ∃ i j s b, PairAt J k i j ∧ Get W j s ∧
    Get f i b ∧ ∀ x, x ∈ₘ c → Sub s x → ¬ x ∈ₘ b) at mark
  refine ⟨y,hy,fun x => (diff x).trans ?_⟩
  constructor
  · rintro ⟨xc,away⟩
    refine ⟨xc,fun i hi => ?_⟩
    obtain ⟨b,g⟩ := hf.2.1 i hi
    obtain ⟨_,o,do',op⟩ := closed i b g
    have xo : x ∈ₘ o := (do' x).mpr ⟨xc,fun xb => away ((un x).mpr ⟨i,b,hi,g,xb⟩)⟩
    obtain ⟨s,hs,sx,sub⟩ := op.2 x xo
    obtain ⟨j,hj⟩ := (hW.2 s).mpr hs
    obtain ⟨k,hk⟩ := hJ.hit Z hi (hW.1.domain hj)
    obtain ⟨_,get,_⟩ := id hk
    exact ⟨k,j,s,hk,(mark k (hJ.1.domain get)).mpr
      ⟨i,j,s,b,hk,hj,g,fun z zc sz => ((do' z).mp (sub z zc sz)).2⟩,hj,sx⟩
  · rintro ⟨xc,h⟩
    refine ⟨xc,fun xb => ?_⟩
    obtain ⟨i,b,hi,g,mem⟩ := (un x).mp xb
    obtain ⟨k,j,s,hk,m,hj,sx⟩ := h i hi
    obtain ⟨_,get,_⟩ := id hk
    obtain ⟨p,q,t,d,hk',hj',g',out⟩ := (mark k (hJ.1.domain get)).mp m
    obtain ⟨rfl,rfl⟩ := hk.unique hk' hJ
    have st := hW.1.2.2 j t s hj' hj
    have db := hf.2.2 i d b g' g
    subst t d
    exact out x xc sx mem

end IU891.Timed.RandomBank
