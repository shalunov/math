import IU845ReturnPart
import IU844PosPart
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}
attribute [local instance] IU844.donorStructure
variable {S E ν T U σ : M}

/-- The donor is instantiated in the reduct of this model. Neither the law
nor a choice of a represented part occurs among the extra arguments. -/
theorem receive (M : Type u) [L.Structure M] : Receiver844 M := by
  intro Z w C μ z o Y q τ s prob raw
  obtain ⟨hw,ad,pc,ez,ho,fair,hq⟩ := s
  have scope' : Scope w C μ z o Y q := ⟨hw,ad,pc,ez,ho,fair,hq⟩
  have zf := sameZF Z
  have lk : IU844.Bridge z w := ⟨zf,ez,hw⟩
  obtain ⟨c,f,g,E,hc,iso,gen,dom⟩ := properties Z hw ez pc
  obtain ⟨ν,hν,link,back⟩ := pushFair Z hw ho fair iso gen dom
  obtain ⟨p,hp,eq⟩ := quotient Z hq iso.dec iso.enc iso.inv
  have null' := (chart iso).raw Z scope' link back hp.1.1 eq raw
  obtain ⟨P,pw⟩ := Z.power Y
  have fp : IU844.FullProbability w Y τ :=
    ⟨⟨P,pw,lawOut Z hw pw (lk.full pw) prob.1⟩,o,prob.2,one.mp ho⟩
  have part := IU844.printed_internal_positive_part_8_4_4 M zf w hw
    (sameAD Z hw ad) c hc ν hν Y p hp τ fp null'
  exact returnPart Z scope' iso gen dom hp.1.1 eq prob.2 part
end IU845.Join

namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C coin z o Y q U τ : M}

/-- Raw test sufficiency at the original arbitrary indicator graph.
In particular no comparison receiver is a hypothesis. -/
theorem raw_suffices (Z : ZF M) (s : Scope w C coin z o Y q) (hu : UF Y U)
    (ind : Indicator z o Y U τ)
    (raw : RawZero w C coin z Y q τ) : Represented w C o Y q τ := by
  have prob := indicator_probability Z s hu (complete_ad Z s.1 s.2.1 hu) ind
  exact normalize_positive_part Z s hu ind (Join.receive M Z w C coin z o Y q τ s prob raw)
end IU845
