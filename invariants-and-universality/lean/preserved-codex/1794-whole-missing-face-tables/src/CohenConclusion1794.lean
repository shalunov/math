import CohenAlephs1794

/-! The general and fixed Cohen instances, on precisely the coded order and given generic, with no continuum or partition-count premise. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen
variable {κ : Cardinal.{u+1}} {O : Obj.{u}} {k : Add κ → Obj.{u}}
  {v : Carrier κ → Obj.{u}} {w : Carrier ℵ₀ × Bool → Obj.{u}}
variable {Θ : Obj.{u}}

theorem cohen_faces_17_9_4 (d : Ground V) (coll : Collection V)
    (hc : C ∈ V) (hr : R ∈ V) (o : OrderCode C R k) (gen : SetGeneric V C R g)
    (bits : CohenBits V K omegaCode H k v w)
    (s : SingularData V K M) (q : GroundPower V K Q) (cf : ∀ y ∈ M, ¬Cofinal V y K)
    (un : omegaCode ∈ M) (b : BethOmega V M Θ) :
    FaceConclusion V C R g K Q Θ := by
  have l : Context V C R g (regular (Add κ)) k := ⟨d,hc,hr,o,cohen_reflects κ,gen⟩
  obtain ⟨count,_,real⟩ := cohen_cardinals_17_9_4 d coll hc hr o gen s q
    (s.ordinal.trans s.short un) (cf _ un) bits
  exact (l.producer coll denseRegular).face_result s q cf un b count real

structure FixedConclusion (V C R g M K Q Θ : Obj.{u}) : Prop where
  jump : LimitAleph (byNames V C g) M K
  bound : AlephOmega (byNames V C g) M Θ
  successor : NextInitial (byNames V C g) K Q
  faces : FaceConclusion V C R g K Q Θ

theorem jump_faces_17_9_4 (d : Ground V) (coll : Collection V)
    (hc : C ∈ V) (hr : R ∈ V) (o : OrderCode C R k) (gen : SetGeneric V C R g)
    (bits : CohenBits V K omegaCode H k v w)
    (gch : GroundGCH V) (a : LimitAleph V M K) (b : AlephOmega V M Θ)
    (hq : Q ∈ V) (oq : OrdinalDomain Q) (next : NextInitial V K Q) :
    FixedConclusion V C R g M K Q Θ := by
  have l : Context V C R g (regular (Add κ)) k := ⟨d,hc,hr,o,cohen_reflects κ,gen⟩
  have p := l.producer coll denseRegular
  have q := a.power gch b.1 hq oq next
  exact ⟨bits.limit_aleph p a b.1.1,bits.aleph_omega p a.ground b,
    bits.next p a.ground hq oq (oq.trans next.1 (a.ordinal.trans a.index b.1.1)) next,
    cohen_faces_17_9_4 d coll hc hr o gen bits (a.data d gch) q
      (a.cofinality d gch b.1 q) b.1.1 (b.beth d gch)⟩

end IU1794.Extension.Internal.Ordinary.Total
end
