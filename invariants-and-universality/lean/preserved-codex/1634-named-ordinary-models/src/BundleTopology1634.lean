import BundleMap1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y W G K A D : ZFSet.{u}}

def SigmaTest (Y A : ZFSet.{u}) :=
  letI : TopologicalSpace ↥Y := realTop Y
  ∃ F : ℕ → Set (↥Y × ↥Y), (∀ n, IsClosed (F n)) ∧
    ∀ x z : ↥Y, pair x.val z.val ∈ A ↔ ∃ n, (x,z) ∈ F n

include U in
theorem slice_in (wm : omega ∈ M) (y : Pow M omega Y)
    (m : W ∈ M) {j} (h : j ∈ grid) (x : ↥Y) : SliceCode W x.val j ∈ Y := by
  obtain ⟨L,_,f,k⟩ := slices_map U wm y m
  exact (pair_mem_prod.mp (f.1 ((k _ x.property _ h _).mpr rfl))).2

section
local instance : TopologicalSpace ↥Y := realTop Y

theorem continuous_slice (w : Injects (prod grid omega) omega W)
    {j} (h : j ∈ grid) (s : ∀ x : ↥Y, SliceCode W x.val j ∈ Y) :
    Continuous (fun x : ↥Y => (⟨_,s x⟩ : ↥Y)) := by
  apply (continuous_induced_rng (f := char Y)).mpr
  apply continuous_pi
  intro k
  obtain ⟨i,a,_⟩ := w.1.2 _ (pair_mem_prod.mpr ⟨h,number_mem k⟩)
  obtain ⟨n,rfl⟩ := numbered (pair_mem_prod.mp (w.1.1 a)).2
  have e (x : ↥Y) : number k ∈ SliceCode W x.val j ↔ number n ∈ x.val := by
    rw [SliceCode,mem_sep,and_iff_right (number_mem k)]
    exact ⟨fun ⟨_,t,u⟩ => func_single w.1 u a ▸ t,fun t => ⟨_,t,a⟩⟩
  have c : Continuous (char Y) := continuous_induced_dom
  have eq : (fun x : ↥Y => char Y ⟨_,s x⟩ k) = fun x => char Y x n := by
    funext x
    unfold char
    split_ifs with h g g
    · rfl
    · exact (g ((e x).mp h)).elim
    · exact (h ((e x).mpr g)).elim
    · rfl
  exact eq.symm ▸ ((continuous_apply n).comp c : Continuous fun x => char Y x n)

include U in
theorem bundle_fsigma (wm : omega ∈ M) (y : Pow M omega Y) (m : W ∈ M)
    (w : Injects (prod grid omega) omega W) (a : SigmaTest Y A) (b : BundleLaw Y W A D) :
    AllFSigma D Y := by
  obtain ⟨F,closed,eq⟩ := a
  intro n t
  have s (k : ℕ) : pair n (number k) ∈ grid := pair_mem_prod.mpr ⟨t,number_mem k⟩
  let L := fun (k : ℕ) (x : ↥Y) => (⟨_,slice_in U wm y m (s k) x⟩ : ↥Y)
  let R := fun (k : ℕ) (p : ↥Y × ↥Y) => (L k p.1,p.2)
  have c (k) : Continuous (R k) :=
    ((continuous_slice w (s k) (slice_in U wm y m (s k))).comp continuous_fst).prodMk continuous_snd
  refine ⟨fun i => R i.unpair.1 ⁻¹' F i.unpair.2,fun i => (closed _).preimage (c _),?_⟩
  ext p
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨u,d,r⟩
    obtain ⟨k,e,h⟩ := (b.2 _ p.1.property _ p.2.property u d n t).mp r
    obtain ⟨k,rfl⟩ := numbered e
    obtain ⟨i,m⟩ := (eq (L k p.1) p.2).mp h
    exact ⟨Nat.pair k i,by rw [Nat.unpair_pair]; exact m⟩
  rintro ⟨i,m⟩
  obtain ⟨u,d,_⟩ := b.1.2 _ (pair_mem_prod.mpr ⟨p.1.property,p.2.property⟩)
  exact ⟨_,d,(b.2 _ p.1.property _ p.2.property _ d n t).mpr
    ⟨_,number_mem i.unpair.1,(eq (L _ p.1) p.2).mpr ⟨_,m⟩⟩⟩

end

end IU1634.Internal
