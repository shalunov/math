import FO874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}

open F

def product (M : Sets.{u}) (S X T : M.obj) : Prop :=
  ∀ t, M.mem t T ↔ ∃ s x, M.mem s S ∧ M.mem x X ∧ t = M.ordered s x

namespace ZF
variable (z : ZF M) {S X T Y V P A f : M.obj}
include z

theorem prod_exists (S X : M.obj) : ∃ T, product M S X T := by
  let B := M.sUnion (M.pair S X)
  let p := ex (ex (both (.mem 1 3) (both (.mem 0 4) (orderedF 2 1 0))))
  obtain ⟨T,h⟩ := z.separation p (push S (push X (fun _ => M.empty))) (M.power (M.power B))
  simp only [p, exH, bothH, memH, orderedH z, push] at h
  refine ⟨T, fun t => ?_⟩
  rw [h]
  refine ⟨And.right,fun q => ⟨?_,q⟩⟩
  obtain ⟨s,x,hs,hx,rfl⟩ := q
  have u : M.mem s B := (z.union_spec _ _).mpr ⟨S,(z.pair_spec _ _ _).mpr (.inl rfl),hs⟩
  have v : M.mem x B := (z.union_spec _ _).mpr ⟨X,(z.pair_spec _ _ _).mpr (.inr rfl),hx⟩
  apply (z.power_spec _ _).mpr
  intro d hd
  apply (z.power_spec _ _).mpr
  intro e he
  rcases (z.pair_spec _ _ _).mp hd with rfl|rfl
  · rcases (z.pair_spec _ _ _).mp he with rfl|rfl <;> exact u
  · rcases (z.pair_spec _ _ _).mp he with rfl|rfl
    · exact u
    · exact v

theorem maps_exists (S X : M.obj) : ∃ E, maps M S X E := by
  obtain ⟨T,ht⟩ := z.prod_exists S X
  let p := Formula.all (.imp (.mem 0 2) (ex (both (.mem 0 4) (both (graphF 2 1 0)
    (.all (.imp (graphF 3 2 0) (.eq 0 1)))))))
  obtain ⟨E,h⟩ := z.separation p (push S (push X (fun _ => M.empty))) (M.power T)
  simp only [p,allH,impH,exH,memH,bothH,graphH z,eqH,push,z.power_spec] at h
  refine ⟨E,fun f => ?_⟩
  rw [h]
  constructor
  · rintro ⟨sub,tot⟩
    constructor
    · intro t ht'
      obtain ⟨s,x,hs,_,rfl⟩ := (ht t).mp (sub _ ht')
      obtain ⟨y,_,hy,hu⟩ := tot s hs
      exact ⟨s,hs, by rw [z.application f s y hy hu, hu _ ht']⟩
    · intro s hs
      obtain ⟨y,hy,hp,hu⟩ := tot s hs
      rw [z.application _ _ _ hp hu]
      exact ⟨hy,hp⟩
  · intro hf
    constructor
    · intro t htf
      obtain ⟨s,hs,rfl⟩ := hf.1 _ htf
      exact (ht _).mpr ⟨s,_,hs,(hf.2 _ hs).1,rfl⟩
    · intro s hs
      exact ⟨_,(hf.2 s hs).1,(hf.2 s hs).2,fun _ hy => (z.app_eq hf hy).symm⟩

theorem powerset_uf (h : uf M S V) (ha : M.mem A V) : M.sub A S :=
  (z.power_spec _ _).mp (h.1 _ ha)

theorem preimage (hf : M.Map f T Y) (A : M.obj) :
    ∃ B, M.sub B T ∧ ∀ t, M.mem t T → (M.mem t B ↔ M.mem (M.app f t) A) := by
  let p := ex (both (graphF 2 1 0) (.mem 0 3))
  obtain ⟨B,h⟩ := z.separation p (push f (push A (fun _ => M.empty))) T
  simp only [p,exH,bothH,graphH z,memH,push] at h
  refine ⟨B,fun t ht => ((h t).mp ht).1,fun t ht => ?_⟩
  rw [h]
  constructor
  · rintro ⟨_,y,hy,ha⟩
    rw [z.app_eq hf hy]; exact ha
  · exact fun ha => ⟨ht,_,(hf.2 _ ht).2,ha⟩

theorem fiber (X A s : M.obj) :
    ∃ D, M.sub D X ∧ ∀ x, M.mem x X → (M.mem x D ↔ M.mem (M.ordered s x) A) := by
  obtain ⟨D,h⟩ := z.separation (graphF 1 2 0) (push A (push s (fun _ => M.empty))) X
  simp only [graphH z,push] at h
  exact ⟨D,fun x hx => ((h x).mp hx).1,fun x hx =>
    ⟨fun q => ((h x).mp q).2,fun q => (h x).mpr ⟨hx,q⟩⟩⟩

theorem subset_ext {A B : M.obj} (ha : M.sub A S) (hb : M.sub B S)
    (he : ∀ s, M.mem s S → (M.mem s A ↔ M.mem s B)) : A = B :=
  z.ext _ _ fun x => ⟨fun h => (he x (ha x h)).mp h, fun h => (he x (hb x h)).mpr h⟩

theorem large_iff (hv : uf M S V) (ha : M.sub A S) (r : M.obj → Prop)
    (hr : ∀ s, M.mem s S → (M.mem s A ↔ r s)) :
    M.mem A V ↔ ∃ E, M.mem E V ∧ ∀ s, M.mem s S → (M.mem s E ↔ r s) := by
  refine ⟨fun h => ⟨A,h,hr⟩, ?_⟩
  rintro ⟨E,hE,eq⟩
  rw [z.subset_ext ha (z.powerset_uf hv hE) (fun s hs => (hr s hs).trans (eq s hs).symm)]
  exact hE
end ZF
end IU874
