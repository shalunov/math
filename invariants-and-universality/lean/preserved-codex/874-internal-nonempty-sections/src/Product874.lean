import Lift874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}

namespace ZF
variable (z : ZF M) {S X T Y V P R A B f W : M.obj}
include z
theorem tensor_uf (hv : uf M S V) (hp : uf M X P) (ht : product M S X T)
    (hr : Tensor M S V X P T R) : uf M T R := by
  have pair : ∀ s, M.mem s S → ∀ x, M.mem x X → M.mem (M.ordered s x) T :=
    fun s hs x hx => (ht _).mpr ⟨s,x,hs,hx,rfl⟩
  refine z.lift_uf hv (Row M X P) (z.rows S X P)
    (fun s hs => large_all hp (pair s hs)) ?_ ?_ ?_ ?_ hr
  · intro s _ n
    obtain ⟨_,_,h⟩ := z.large_point hp n
    exact z.empty_spec _ h
  · intro A B h s _ q
    obtain ⟨D,hd,hD⟩ := z.fiber X B s
    obtain ⟨E,he,hE⟩ := q
    refine ⟨D,hp.2.2.2.1 _ _ ?_ hd he,hD⟩
    intro x hx
    have y := z.powerset_uf hp he _ hx
    exact (hD _ y).mpr (h _ ((hE _ y).mp hx))
  · intro A B D h s _
    constructor
    · rintro ⟨E,he,hE⟩
      have mono : ∀ C, M.sub D C → Row M X P C s := by
        intro C hc
        obtain ⟨F,hf,hF⟩ := z.fiber X C s
        refine ⟨F,hp.2.2.2.1 _ _ ?_ hf he,hF⟩
        intro x hx
        have y := z.powerset_uf hp he _ hx
        exact (hF _ y).mpr (hc _ ((hE _ y).mp hx))
      exact ⟨mono A (fun x hx => ((h x).mp hx).1),mono B (fun x hx => ((h x).mp hx).2)⟩
    · rintro ⟨ha,hb⟩
      exact (large_congr (fun x _ => h (M.ordered s x))).mpr (large_and hp ha hb)
  · intro A B h s hs
    apply Iff.trans _ (z.large_neg hp (z.fiber X A s))
    apply large_congr
    intro x hx
    rw [h]
    exact ⟨And.right,fun a => ⟨pair s hs x hx,a⟩⟩

theorem prodRK_iff (ht : product M S X T) (hr : Tensor M S V X P T R) :
    prodRK M Y W S V X P ↔ rk M Y W T R := by
  have eq (f : M.obj) (hf : M.Map f T Y) (A : M.obj) :
      Large M T R (fun t => M.mem (M.app f t) A) ↔
      Large M S V (fun s => Large M X P (fun x => M.mem (M.app f (M.ordered s x)) A)) := by
    obtain ⟨B,hB,hb⟩ := z.preimage hf A
    have e : Large M T R (fun t => M.mem (M.app f t) A) ↔ M.mem B R := by
      constructor
      · rintro ⟨D,hd,hD⟩
        rw [z.subset_ext hB ((hr D).mp hd).1 (fun t h => (hb _ h).trans (hD _ h).symm)]
        exact hd
      · exact fun h => ⟨B,h,hb⟩
    rw [e,hr]
    have c : Large M S V (Row M X P B) ↔
        Large M S V (fun s => Large M X P (fun x => M.mem (M.app f (M.ordered s x)) A)) :=
      large_congr fun s hs => large_congr fun x hx => hb _ ((ht _).mpr ⟨s,x,hs,hx,rfl⟩)
    exact ⟨fun h => c.mp h.2,fun h => ⟨hB,c.mpr h⟩⟩
  constructor
  · rintro ⟨T',f,ht',hf,h⟩
    have e : T' = T := z.ext _ _ fun x => (ht' x).trans (ht x).symm
    subst T'
    exact ⟨f,hf,fun A ha => (h A ha).trans (eq f hf A).symm⟩
  · rintro ⟨f,hf,h⟩
    exact ⟨T,f,ht,hf,fun A ha => (h A ha).trans (eq f hf A)⟩

theorem prodRK_actual (hv : uf M S V) (hp : uf M X P) (hw : uf M Y W) :
    ∃ T R, product M S X T ∧ Tensor M S V X P T R ∧ uf M T R ∧
      (prodRK M Y W S V X P ↔ ∃ f, M.Map f T Y ∧ Image M T R Y f W) := by
  obtain ⟨T,ht⟩ := z.prod_exists S X
  obtain ⟨R,hr⟩ := z.tensor_exists S V X P T
  exact ⟨T,R,ht,hr,z.tensor_uf hv hp ht hr,(z.prodRK_iff ht hr).trans (z.rk_image hw)⟩

theorem law_unique {C d I a G Q U : M.obj}
    (h : law M C d I a G Q U) (h' : law M C d I a G X P) : Q = X ∧ U = P := by
  have e : Q = X := z.ext _ _ fun o => (h.1 o).trans (h'.1 o).symm
  subst X
  exact ⟨rfl,z.subset_ext h.2.1.1 h'.2.1.1 fun A ha =>
    (h.2.2 A ((z.power_spec _ _).mp ha)).trans (h'.2.2 A ((z.power_spec _ _).mp ha)).symm⟩
end ZF
#print axioms ZF.prodRK_actual
#print axioms ZF.law_unique
end IU874
