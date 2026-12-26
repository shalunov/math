import IU845BPTopology
import IU892DRegularity
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}
namespace Category
attribute [local instance] modelBP
variable {P V H K z' : M}

theorem fromAD (Z : ZF M) (hw : Omega w) (ad : AD w) (ez : EmptySet z)
    (pc : Power w C) (sub : Sub V C) : HasBP w C V := by
  obtain ⟨c,f,g,E,hc,iso,_,_⟩ := properties Z hw ez pc
  obtain ⟨A,pre⟩ := (sameZF Z).preimage iso.enc.1 V
  have s : IU.SmallTests.Sub A c := by
    intro a aa
    obtain ⟨_,_,ax⟩ := (pre a).mp aa
    exact iso.enc.1.domain ax
  have bp := IU.SmallTests.arbitrary_baire (zfBP Z) (omegaBP Z hw)
    (adBP Z hw ad) (cantorBP hc) s
  exact hasBP Z hw hc (chart iso) bp (iso.forth pre sub)
end Category
end IU845.Join

namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C coin z o Y q U τ : M}

theorem complete_by_baire (Z : ZF M) (s : Scope w C coin z o Y q) (hu : UF Y U) :
    Complete w Y U := by
  by_contra bad
  obtain ⟨V,sub,_,nbp⟩ := incomplete_non_baire Z s.1 s.2.2.1 hu bad
  exact nbp (Join.Category.fromAD Z s.1 s.2.1 s.2.2.2.1 s.2.2.1 sub)

theorem expected_suffices (Z : ZF M) (s : Scope w C coin z o Y q) (hu : UF Y U)
    (ind : Indicator z o Y U τ) (hit : ExpectedZero w C coin z o Y q τ) :
    Represented w C o Y q τ :=
  raw_suffices Z s hu ind ((zero_expected_iff_raw Z s ind).mp hit)

theorem commutation_suffices (Z : ZF M) (s : Scope w C coin z o Y q) (hu : UF Y U)
    (ind : Indicator z o Y U τ) (comm : Commutes w C coin z Y U) :
    Represented w C o Y q τ :=
  raw_suffices Z s hu ind (commutes_raw Z s hu ind comm)
end IU845
