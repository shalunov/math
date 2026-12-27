import Carriers874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}

open F
def Large (M : Sets.{u}) (S V : M.obj) (r : M.obj → Prop) : Prop :=
  ∃ E, M.mem E V ∧ ∀ s, M.mem s S → (M.mem s E ↔ r s)
def Row (M : Sets.{u}) (X P A s : M.obj) : Prop :=
  Large M X P fun x => M.mem (M.ordered s x) A
def Tensor (M : Sets.{u}) (S V X P T R : M.obj) : Prop :=
  ∀ A, M.mem A R ↔ M.sub A T ∧ Large M S V (Row M X P A)
def Image (M : Sets.{u}) (T R Y f W : M.obj) : Prop :=
  ∀ A, M.mem A W ↔ M.sub A Y ∧ Large M T R (fun t => M.mem (M.app f t) A)

namespace ZF
variable (z : ZF M) {S X T Y V P R A f W : M.obj}
include z

def rowF (X P A s : Nat) : Formula :=
  ex (both (.mem 0 (P+1)) (.all (.imp (.mem 0 (X+2))
    (iffF (.mem 0 1) (graphF (A+2) (s+2) 0)))))
theorem rowH (v : Nat → M.obj) (x p a s : Nat) :
    Formula.holds M.mem v (rowF x p a s) ↔ Row M (v x) (v p) (v a) (v s) := by
  simp only [rowF,exH,bothH,memH,allH,impH,iffH,graphH z,push]
  rfl

theorem rows (S X P A : M.obj) :
    ∃ E, M.sub E S ∧ ∀ s, M.mem s S → (M.mem s E ↔ Row M X P A s) := by
  obtain ⟨E,h⟩ := z.separation (rowF 1 2 3 0)
    (push X (push P (push A (fun _ => M.empty)))) S
  simp only [rowH z,push] at h
  exact ⟨E,fun x hx => ((h x).mp hx).1,fun x hx =>
    ⟨fun q => ((h x).mp q).2,fun q => (h x).mpr ⟨hx,q⟩⟩⟩

theorem tensor_exists (S V X P T : M.obj) : ∃ R, Tensor M S V X P T R := by
  let p := ex (both (.mem 0 3) (.all (.imp (.mem 0 3)
    (iffF (.mem 0 1) (rowF 5 6 2 0)))))
  obtain ⟨R,h⟩ := z.separation p
    (push S (push V (push X (push P (fun _ => M.empty))))) (M.power T)
  simp only [p,exH,bothH,memH,allH,impH,iffH,rowH z,push,z.power_spec] at h
  exact ⟨R,h⟩

theorem image_exists (hf : M.Map f T Y) (R : M.obj) : ∃ W, Image M T R Y f W := by
  let p := ex (both (.mem 0 3) (.all (.imp (.mem 0 3)
    (iffF (.mem 0 1) (ex (both (graphF 6 1 0) (.mem 0 3)))))))
  obtain ⟨W,h⟩ := z.separation p
    (push T (push R (push f (fun _ => M.empty)))) (M.power Y)
  simp only [p,exH,bothH,memH,allH,impH,iffH,graphH z,push,z.power_spec] at h
  refine ⟨W,fun A => ?_⟩
  rw [h]
  apply and_congr_right
  intro _
  apply exists_congr
  intro B
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨y,hy,ha⟩; rw [z.app_eq hf hy]; exact ha
  · exact fun ha => ⟨_,(hf.2 _ ht).2,ha⟩

omit z in
theorem large_congr {r t : M.obj → Prop}
    (h : ∀ s, M.mem s S → (r s ↔ t s)) :
    Large M S V r ↔ Large M S V t := by
  constructor
  · rintro ⟨E,hE,hr⟩
    exact ⟨E,hE,fun x hx => (hr x hx).trans (h x hx)⟩
  · rintro ⟨E,hE,ht⟩
    exact ⟨E,hE,fun x hx => (ht x hx).trans (h x hx).symm⟩

theorem rk_image (hw : uf M Y W) :
    rk M Y W T R ↔ ∃ f, M.Map f T Y ∧ Image M T R Y f W := by
  constructor
  · rintro ⟨g,hg,h⟩
    exact ⟨g,hg,fun A =>
      ⟨fun ha => ⟨z.powerset_uf hw ha,(h A (z.powerset_uf hw ha)).mp ha⟩,
        fun ⟨ha,hb⟩ => (h A ha).mpr hb⟩⟩
  · rintro ⟨g,hg,h⟩
    exact ⟨g,hg,fun A ha => ⟨fun ha' => ((h A).mp ha').2,
      fun q => (h A).mpr ⟨ha,q⟩⟩⟩
end ZF
end IU874
