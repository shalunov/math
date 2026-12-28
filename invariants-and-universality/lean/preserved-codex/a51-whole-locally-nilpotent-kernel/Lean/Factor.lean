module

public import Budget
public import Control

/-!
A fixed list of kernel letters, chosen before any pasting. On a
controlled domain a same-color ambient move factors into a bounded
kernel word and one of finitely many chart corrections.
-/
@[expose] public section
noncomputable section
namespace Weiss.Lift
open Classical Set
open scoped Pointwise

variable {G X Q : Type*} [Group G] [Group Q] [MulAction G X]
  {K : Subgroup G} [K.Normal] {Y A : Set X} {c : Chart K Y Q}
  {S T U E V C : Set G} {t : G} {x y : X} {D r n : ℕ}

def twists (U E : Set G) := ⋃ t ∈ U, twist t E

theorem twistsFinite (hu : U.Finite) (he : E.Finite) : (twists U E).Finite :=
  hu.biUnion fun _ _ => he.image _

theorem twistsSub (U : Set G) (ek : E ⊆ (K : Set G)) : twists U E ⊆ (K : Set G) := by
  intro a h
  obtain ⟨t,_,v⟩ := mem_iUnion₂.mp h
  exact sub_twist ek (Window.norm t) v

theorem twistInside (ht : t ∈ U) (u : twists U E ⊆ V) :
    twist t (E^r) ⊆ V^r := (twist_word _ _ _).trans (pow_subset_pow_left
      (fun _ h => u (mem_iUnion₂.mpr ⟨_,ht,h⟩)))

theorem factor (ht : Test T) (se : S ⊆ E) (u : twists (T*T)⁻¹ S ⊆ E)
    (h : Step (localT (S^r) T) x y) :
    ∃ t ∈ T*T, Step (E^(r+r+r)) x (t⁻¹ • y) := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨g₁,h₁,z,hz,rfl⟩ := mem_mul.mp hg
  obtain ⟨g₂,h₂,v,hv,rfl⟩ := mem_mul.mp h₁
  obtain ⟨g₃,h₃,y,hy,rfl⟩ := mem_mul.mp h₂
  obtain ⟨a,ha,w,hw,rfl⟩ := mem_mul.mp h₃
  have aux {b : G} (b' : b ∈ S^r) (t : G) (l : t ∈ T*T) : t⁻¹*b*t ∈ E^r := by
    have z := twistInside (r := r) (inv_mem_inv.mpr l) u
      (mem_image_of_mem (MulAut.conj t⁻¹) b')
    simpa only [MulAut.conj_apply,inv_inv] using z
  have p := mul_mem_mul hw hv
  have q : v ∈ T*T := by simpa only [one_mul] using mul_mem_mul ht.one hv
  refine ⟨w*v,p,((w*v)⁻¹*a*(w*v))*(v⁻¹*y*v)*z,?_,?_⟩
  · rw [pow_add,pow_add]
    exact mul_mem_mul (mul_mem_mul (aux ha _ p) (aux hy _ q)) (pow_subset_pow_left se hz)
  rw [← mul_smul]
  congr 1
  group

omit [K.Normal] in
theorem projected (a : Ordered.Covered c A) (hx : x ∈ A) (h : Step (K : Set G) x (t • x)) :
    t ∈ c.L ∧ c.δ t = 1 := by
  obtain ⟨k,hk,eq⟩ := h
  obtain ⟨p,q⟩ := c.ker k hk
  have j : k⁻¹*t ∈ c.L := a.stay hx (by rwa [mul_smul,← eq,inv_smul_smul])
  have l : t ∈ c.L := by simpa only [mul_inv_cancel_left] using c.L.mul_mem p j
  exact ⟨l,(a.unique hx l p eq.symm).trans q⟩

omit [K.Normal] in
theorem correct (a : Ordered.Covered c A)
    (known : ∀ t ∈ T*T, t ∈ c.L → c.δ t = 1 → ∀ x ∈ A, Step C x (t • x))
    (ht : Test T) (se : S ⊆ E) (u : twists (T*T)⁻¹ S ⊆ E)
    (cv : C ⊆ V) (v : twists (T*T) E ⊆ V)
    {f : X → Fin n} (b : ∀ t ∈ T*T, Blocks K t (E^r) f)
    (l : radius D ≤ r) (hx : x ∈ A) (eq : f x = f y)
    (step : Step (localT (localS S D) T) x y) (he : Test E) :
    Step (V^(radius D)) x y := by
  obtain ⟨t,ht',e⟩ := factor ht se u step
  obtain ⟨B,_,kb,z⟩ := b t ht'
  obtain ⟨p,q⟩ := projected a hx ((z x y
    (e.mono (pow_subset_pow_right he.one (by unfold radius at l; omega))) eq).mono kb)
  have first := (known t ht' p q x hx).mono cv
  have last := (e.twist t).mono (twistInside ht' v)
  rw [smul_inv_smul] at last
  rw [radius,pow_succ]
  exact last.comp first

end Weiss.Lift
