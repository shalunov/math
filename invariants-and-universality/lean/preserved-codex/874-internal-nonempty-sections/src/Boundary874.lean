import AE874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}


def FullImage (M : Sets.{u}) (C d I a D : M.obj) : Prop :=
  AE M C I fun z => ∃ o, M.mem o D ∧ Sample M C d I a z o

def DecideOrbitEvents (M : Sets.{u}) (C d I a G : M.obj) : Prop :=
  ∀ D, (∀ o, M.mem o D → ∃ x, tuple M C I x ∧ orbit M C I G x o) →
    FullImage M C d I a D ∨
    AE M C I (fun z => ∃ o, (∃ x, tuple M C I x ∧ orbit M C I G x o) ∧
      ¬ M.mem o D ∧ Sample M C d I a z o)

def OrbitDecision : Prop :=
  ∀ M : Sets.{u}, ZF M → AD M →
    ∃ C d, maps M M.omega M.two C ∧ doubling M d ∧
      ∀ I a G, finite M I → action M C I a G → DecideOrbitEvents M C d I a G

namespace ZF
variable (z : ZF M) {C d I a G Q W S D : M.obj}

theorem law_iff :
    law M C d I a G Q W ↔ Quotient M C I G Q ∧ uf M Q W ∧
      ∀ D, M.sub D Q → (M.mem D W ↔ FullImage M C d I a D) := by
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro D
  apply forall_congr'
  intro _
  apply iff_congr Iff.rfl
  constructor
  · intro h
    exact ae_mono h fun _ _ ⟨o,x,g,p,q⟩ => ⟨o,g,x,p,q⟩
  · intro h
    exact ae_mono h fun _ _ ⟨o,g,x,p,q⟩ => ⟨o,x,g,p,q⟩

theorem law_decides (h : law M C d I a G Q W) : DecideOrbitEvents M C d I a G := by
  obtain ⟨hq,hu,hf⟩ := law_iff.mp h
  intro D hd
  have hD : M.sub D Q := fun o ho => (hq _).mpr (hd o ho)
  rcases hu.2.2.2.2.2 D hD with hw|⟨B,hb,hB⟩
  · exact .inl ((hf _ hD).mp hw)
  have h' := (hf B (fun o ho => ((hB _).mp ho).1)).mp hb
  refine .inr (ae_mono h' ?_)
  rintro v _ ⟨o,ho,q⟩
  obtain ⟨hm,hn⟩ := (hB o).mp ho
  exact ⟨o,(hq o).mp hm,hn,q⟩

include z
theorem principal {p : M.obj} (hp : M.mem p S) : ∃ V, uf M S V := by
  obtain ⟨V,h⟩ := z.separation (.mem 1 0) (fun _ => p) (M.power S)
  simp only [F.memH,push,z.power_spec] at h
  refine ⟨V,fun A ha => (z.power_spec _ _).mpr ((h A).mp ha).1,
    (h S).mpr ⟨fun _ g => g,hp⟩,
    fun e => z.empty_spec _ ((h _).mp e).2,
    fun A B hab hbs ha => (h _).mpr ⟨hbs,hab _ ((h A).mp ha).2⟩,?_,?_⟩
  · intro A B hA hB
    obtain ⟨D,hd⟩ := z.inter A B
    exact ⟨D,(h _).mpr ⟨fun x hx => ((h _).mp hA).1 _ ((hd x).mp hx).1,
      (hd _).mpr ⟨((h _).mp hA).2,((h _).mp hB).2⟩⟩,hd⟩
  · intro A hA
    rcases Classical.em (M.mem p A) with q|q
    · exact .inl ((h _).mpr ⟨hA,q⟩)
    obtain ⟨D,hd⟩ := z.complement S A
    exact .inr ⟨D,(h D).mpr ⟨fun x hx => ((hd x).mp hx).1,(hd p).mpr ⟨hp,q⟩⟩,hd⟩
end ZF

theorem necessary_decision : Printed.{u} → OrbitDecision.{u} := by
  intro h M z ad
  obtain ⟨C,d,hc,hd,m⟩ := claim_iff_printed.mpr h M z ad
  refine ⟨C,d,hc,hd,fun I a G hi hg => ?_⟩
  obtain ⟨V,hv⟩ := z.principal z.one_mem
  obtain ⟨_,_,_,_,l,_,_⟩ := m I I a a G G M.one V hi hi hg hg hv
  exact ZF.law_decides l

#print axioms necessary_decision
#print axioms OrbitDecision
end IU874
