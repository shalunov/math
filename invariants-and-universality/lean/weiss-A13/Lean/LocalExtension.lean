module

public import LocalReadings

/-!
Finite local covers pass from a quotient to an extension by a
finitely generated normal nilpotent subgroup. This is used only
inside the proof of the quotient rule on free symbolic models.
-/

@[expose] public section
noncomputable section
namespace Weiss.Window

open Classical Set
open scoped Pointwise

def AllRules (P : Type*) [Group P] :=
  ∀ C : P → Type, (∀ h, Finite (C h)) →
  ∃ k : ℕ, ∀ U : Set P, Test U → Nonempty (Rule U C k)

variable {G X P : Type*} [Group G] [Group P] [MulAction G X]
  {K : Subgroup G} {Q J : Set G}

theorem normalized (π : G →* P) (surj : Function.Surjective π) :
    ∃ t : P → G, t 1 = 1 ∧ ∀ r, π (t r) = r := by
  choose u hu using surj
  refine ⟨fun r => if r = 1 then 1 else u r,ite_eq_left rfl,?_⟩
  intro r
  dsimp only
  by_cases h : r = 1
  · rw [ite_eq_left h,map_one,h]
  rw [ite_eq_right h,hu]

namespace Locality

variable (L : Locality G X)

theorem tagColor (π : G →* P) (ker : K = π.ker) {t : P → G} (sect : ∀ r, π (t r) = r)
    {n : ℕ} (h : P) (pal : L.Palette K (closeTest {t h}) (n+1))
    (hq : Test Q) (hj : Test J) (jk : J ⊆ (K : Set G)) :
    ∃ f : X → Fin (n+1), L.Fib f ∧
    ∀ x : X, ∀ r : P, t r ∈ Q → t (h*r) ∈ Q → h ≠ 1 →
      ∀ y, Step J (t (h*r) • x) y → f (t r • x) ≠ f y := by
  let D := closeTest {t h}
  let B := (J * Q * Q) ∩ (D * (K : Set G))
  obtain ⟨f,mf,sep,_⟩ := pal B (((hj.fin.mul hq.fin).mul hq.fin).inter_of_left _)
    inter_subset_right
  refine ⟨f,mf,?_⟩
  ·
    rintro x r hr hrs nh y ⟨j,hj',rfl⟩ same
    let g := j * t (h*r) * (t r)⁻¹
    have proj : π g = h := by
      have u := jk hj'
      rw [ker] at u
      unfold g
      rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp u,sect,sect,one_mul,mul_inv_cancel_right]
    have kg : (t h)⁻¹ * g ∈ K := by
      rw [ker,MonoidHom.mem_ker,map_mul,map_inv,sect,proj,inv_mul_cancel]
    have bg : g ∈ B := ⟨mul_mem_mul (mul_mem_mul hj' hrs) (hq.inv hr),
      mem_mul.mpr ⟨t h,subset_close (mem_singleton _),_,kg,mul_inv_cancel_left _ _⟩⟩
    have k := sep (t r • x) g bg (by
      unfold g
      rw [mul_smul,inv_smul_smul,mul_smul]
      exact same)
    rw [ker] at k
    exact nh (proj.symm.trans (MonoidHom.mem_ker.mp k))

theorem extension [IsCancelSMul G X] [K.Normal] [Group.IsNilpotent K]
    (π : G →* P) (surj : Function.Surjective π) (ker : K = π.ker)
    (fg : K.FG) (geom : AllRules P) :
    ∃ m, ∀ S : Set G, Test S → L.Cover S m := by
  obtain ⟨t,t1,sect⟩ := normalized π surj
  obtain ⟨q,cuts⟩ := L.cuts fg
  choose n pal using fun h : P => L.palette fg (toTest (finite_singleton (t h)))
  let C (h : P) := Set (Fin (n h + 1))
  obtain ⟨k,get⟩ := geom C (fun _ => inferInstance)
  refine ⟨q+k,?_⟩
  intro S hs
  let U := closeTest (π '' S)
  have hu : Test U := toTest (hs.fin.image _)
  obtain ⟨R⟩ := get U hu
  let Q := closeTest (t '' R.V)
  have hq : Test Q := toTest ((R.finite hu).image _)
  have inQ (r) (hr : r ∈ R.V) : t r ∈ Q := subset_close (mem_image_of_mem _ hr)
  let E := closeTest ((Q * S * Q) ∩ (K : Set G))
  have he : Test E := toTest ((hq.sandwich hs).fin.inter_of_left _)
  have ek : E ⊆ (K : Set G) := close_sub inter_subset_right
  obtain ⟨d,W,b⟩ := cuts E he ek _ (hq.sandwich hs)
  let Y := remaining univ W
  have my : L.good Y := L.rem b.localSet
  let Z := remaining univ (fun j => tube Q (W j))
  have mz : L.good Z := L.rem (fun j => L.nearby hq.fin (b.localSet j))
  have active (x) (hx : x ∈ Z) (r) (hr : r ∈ R.V) : t r • x ∈ Y :=
    remaining_iff.mpr ⟨mem_univ _,fun j h => (remaining_iff.mp hx).2 j
      ⟨_,h,(t r)⁻¹,hq.inv (inQ _ hr),inv_smul_smul _ _⟩⟩
  have high (j) : L.good (tube Q (W j)) ∧ Small S (tube Q (W j)) (Q.ncard*d) := by
    refine ⟨L.nearby hq.fin (b.localSet j),(b.cut j).lift hq.fin ?_ Subset.rfl⟩
    intro a b x y e1 e2 e
    exact ((e2.symm hq).comp e).comp e1
  let a (x : X) (r : P) := Comp E Y (t r • x)
  have sync : ∀ x ∈ Z, ∀ y ∈ Z, Step S x y → ∃ u ∈ U,
      ∀ r ∈ R.V, r*u ∈ R.V → a y r = a x (r*u) := by
    rintro x hx _ hy ⟨g,hg,rfl⟩
    refine ⟨π g,subset_close (mem_image_of_mem _ hg),?_⟩
    intro r hr hrs
    have step : Step E (t (r*π g) • x) (t r • g • x) := by
      have e : t r * g * (t (r*π g))⁻¹ ∈ K := by
        rw [ker,MonoidHom.mem_ker,map_mul,map_mul,map_inv,sect,sect,mul_inv_cancel]
      refine ⟨_,subset_close ⟨mul_mem_mul (mul_mem_mul (inQ r hr) hg)
        (hq.inv (inQ _ hrs)),e⟩,?_⟩
      rw [mul_smul,inv_smul_smul,mul_smul]
    exact (sameComp he ((Reach.refl (active x hx _ hrs)).tail step (active _ hy r hr))).symm
  choose f mf sep using fun h => L.tagColor π ker sect h (pal h) hq (he.pow d) (sub_pow ek d)
  let tag (h : P) (A : Set X) : C h := f h '' A
  let w (x : X) : Tape C := observe a tag x
  have proper (x) (hx : x ∈ Z) : Legal R.I R.V (w x) := by
    intro h hh r hr hrs eq
    have r0 : f h (t r • x) ∈ w x h r :=
      mem_image_of_mem _ (show t r • x ∈ a x r from Reach.refl (active x hx r hr))
    rw [eq] at r0
    obtain ⟨y,hy,ey⟩ := r0
    exact sep h x r (inQ _ hr) (inQ _ hrs) (fun e => R.nonid (e ▸ hh)) y
      (b.rest.step he hy) ey.symm
  have localRead : L.Fib (fun x => R.read (w x)) :=
    L.read R (fun h r => L.componentTags he b.rest my (mf h) (t r))
  refine L.coverSum high mz Subset.rfl localRead (hq.fin.mul (he.pow d).fin) ?_
  intro i x y p
  obtain ⟨r,hr,eq⟩ := R.follow (a := a) (b := tag) hu sync proper p
  have rv : r⁻¹ ∈ R.V := by
    simpa using R.guard_mem (mul_mem_mul R.start (R.pad hu R.base)) (R.pad hu hr)
  have member : t r⁻¹ • y ∈ a y r⁻¹ := Reach.refl (active y p.right.1 _ rv)
  rw [eq] at member
  have step := b.rest.step he (show Reach E Y (t 1 • x) (t r⁻¹ • y) from member)
  rw [t1,one_smul] at step
  exact (show Step Q (t r⁻¹ • y) y from ⟨_,hq.inv (inQ _ rv),inv_smul_smul _ _⟩).comp step

end Locality
end Weiss.Window
end
end
