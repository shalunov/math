import Tensor874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}

open F
namespace ZF
variable (z : ZF M) {S X T Y V P R A B f W : M.obj}
include z
theorem complement (T A : M.obj) :
    ∃ B, ∀ x, M.mem x B ↔ M.mem x T ∧ ¬ M.mem x A := by
  obtain ⟨B,h⟩ := z.separation (neg (.mem 0 1)) (fun _ => A) T
  simp only [negH,memH,push] at h
  exact ⟨B,h⟩
theorem inter (A B : M.obj) :
    ∃ E, ∀ x, M.mem x E ↔ M.mem x A ∧ M.mem x B := by
  obtain ⟨D,h⟩ := z.separation (.mem 0 1) (fun _ => B) A
  simp only [memH,push] at h
  exact ⟨D,h⟩

omit z in
theorem large_and (hv : uf M S V) {r t : M.obj → Prop}
    (hr : Large M S V r) (ht : Large M S V t) : Large M S V (fun s => r s ∧ t s) := by
  obtain ⟨A,hA,ha⟩ := hr
  obtain ⟨B,hB,hb⟩ := ht
  obtain ⟨E,hE,h⟩ := hv.2.2.2.2.1 _ _ hA hB
  exact ⟨E,hE,fun x hx => (h x).trans (and_congr (ha x hx) (hb x hx))⟩
theorem large_point (hv : uf M S V) {r : M.obj → Prop}
    (hr : Large M S V r) : ∃ x, M.mem x S ∧ r x := by
  obtain ⟨E,hE,h⟩ := hr
  apply Classical.byContradiction
  intro n
  have he : E = M.empty := z.ext _ _ fun x =>
    ⟨fun hx => have xs := z.powerset_uf hv hE x hx
               False.elim (n ⟨x,xs,(h x xs).mp hx⟩),fun hx => False.elim (z.empty_spec x hx)⟩
  exact hv.2.2.1 (he ▸ hE)
theorem large_neg (hv : uf M S V) {r : M.obj → Prop}
    (h : ∃ D, M.sub D S ∧ ∀ x, M.mem x S → (M.mem x D ↔ r x)) :
    Large M S V (fun x => ¬ r x) ↔ ¬ Large M S V r := by
  constructor
  · intro hn hr
    obtain ⟨_,_,no,yes⟩ := z.large_point hv (large_and hv hn hr)
    exact no yes
  · intro hn
    obtain ⟨D,hd,hD⟩ := h
    rcases hv.2.2.2.2.2 _ hd with h' | ⟨B,hB,hb⟩
    · exact False.elim (hn ⟨D,h',hD⟩)
    · refine ⟨B,hB,fun x hx => ?_⟩
      rw [hb,hD x hx]
      exact ⟨And.right,fun a => ⟨hx,a⟩⟩
omit z in
theorem large_all (hv : uf M S V) {r : M.obj → Prop}
    (hr : ∀ s, M.mem s S → r s) : Large M S V r :=
  ⟨S,hv.2.1,fun s hs => ⟨fun _ => hr s hs, fun _ => hs⟩⟩

theorem lift_uf (hv : uf M S V) (r : M.obj → M.obj → Prop)
    (hr : ∀ A, ∃ E, M.sub E S ∧ ∀ x, M.mem x S → (M.mem x E ↔ r A x))
    (hrT : ∀ s, M.mem s S → r T s)
    (hr0 : ∀ s, M.mem s S → ¬ r M.empty s)
    (hrm : ∀ A B, M.sub A B → ∀ s, M.mem s S → r A s → r B s)
    (hri : ∀ A B D, (∀ x, M.mem x D ↔ M.mem x A ∧ M.mem x B) →
      ∀ s, M.mem s S → (r D s ↔ r A s ∧ r B s))
    (hrc : ∀ A B, (∀ x, M.mem x B ↔ M.mem x T ∧ ¬ M.mem x A) →
      ∀ s, M.mem s S → (r B s ↔ ¬ r A s))
    (hR : ∀ A, M.mem A R ↔ M.sub A T ∧ Large M S V (r A)) : uf M T R := by
  refine ⟨fun A ha => (z.power_spec _ _).mpr ((hR A).mp ha).1,
    (hR T).mpr ⟨fun _ h => h,large_all hv hrT⟩,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨x,hx,hn⟩ := z.large_point hv ((hR _).mp h).2
    exact hr0 _ hx hn
  · intro A B hab hbt ha
    obtain ⟨E,he,hE⟩ := hr B
    obtain ⟨D,hd,hD⟩ := ((hR _).mp ha).2
    refine (hR _).mpr ⟨hbt,E,?_,hE⟩
    refine hv.2.2.2.1 _ _ ?_ he hd
    intro s hs
    have h := z.powerset_uf hv hd s hs
    exact (hE _ h).mpr (hrm _ _ hab _ h ((hD _ h).mp hs))
  · intro A B ha hb
    obtain ⟨D,hd⟩ := z.inter A B
    refine ⟨D,(hR _).mpr ⟨fun x hx => ((hR _).mp ha).1 _ ((hd x).mp hx).1,?_⟩,hd⟩
    exact (large_congr (hri _ _ _ hd)).mpr (large_and hv ((hR _).mp ha).2 ((hR _).mp hb).2)
  · intro A ha
    rcases Classical.em (Large M S V (r A)) with h|h
    · exact .inl ((hR A).mpr ⟨ha,h⟩)
    obtain ⟨B,hb⟩ := z.complement T A
    exact .inr ⟨B,(hR _).mpr ⟨fun x hx => ((hb _).mp hx).1,
      (large_congr (hrc _ _ hb)).mpr ((z.large_neg hv (hr A)).mpr h)⟩,hb⟩

theorem image_uf (hr : uf M T R) (hf : M.Map f T Y) (hw : Image M T R Y f W) :
    uf M Y W := by
  apply z.lift_uf hr (fun A t => M.mem (M.app f t) A) (z.preimage hf)
    (fun t ht => (hf.2 t ht).1) (fun t _ => z.empty_spec _) (fun _ _ h _ _ => h _)
    (fun _ _ _ h _ _ => h _) _ hw
  intro A B h t ht
  rw [h]
  exact ⟨And.right,fun a => ⟨(hf.2 t ht).1,a⟩⟩
end ZF
end IU874
