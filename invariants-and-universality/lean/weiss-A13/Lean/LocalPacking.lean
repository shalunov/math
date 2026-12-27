module

public import LocalAlgebra

/-!
A fixed finite set of cosets of a finitely generated normal nilpotent
subgroup can be handled with a fixed palette, at every horizontal scale.
Only the subgroup balls have polynomial growth. The argument for choosing
a scale generalizes BorelProof.Polynomial, Poly.ratio.
-/

@[expose] public section
noncomputable section
namespace Weiss.Window

open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] {K : Subgroup G}
  {D F B S : Set G} {d : ℕ}

/-- A fixed expansion factor, with arbitrarily large good scales. -/
theorem expandScale (h : Poly F 1 d) (hf : Test F) (b : ℕ) (hb : 0 < b) (L : ℕ) :
    ∃ r : ℕ, L ≤ r ∧ (F ^ (b*r)).ncard ≤ (F ^ r).ncard * (2 * (2*b)^d) := by
  let n := L+1
  let P := 2 * (2*b)^d
  let f (i : ℕ) := (F ^ (L*b^i)).ncard
  have small : f n < P ^ n := by
    have bn : 1 ≤ b^n := Nat.pow_pos hb
    have ln : L*b^n+1 ≤ (2*b)^n := by
      rw [mul_pow]
      calc
        _ ≤ L*b^n + b^n := Nat.add_le_add_left bn _
        _ = (L+1)*b^n := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n)).le
    have h2 : 1 < 2^n := by have := Nat.lt_two_pow_self (n := n); unfold n at *; omega
    calc
      _ ≤ 1 * (L*b^n+1)^d := h _
      _ ≤ 1 * ((2*b)^n)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ln _)
      _ < 2^n * ((2*b)^n)^d := Nat.mul_lt_mul_of_pos_right h2
        (Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (by decide) hb)))
      _ = P^n := by unfold P; rw [mul_pow 2 ((2*b)^d),← pow_mul, Nat.mul_comm n d,pow_mul]
  by_contra! bad
  have lower (i : ℕ) : P^i ≤ f i := by
    induction i with
    | zero => rw [pow_zero]; exact (hf.pow _).size
    | succ i ih =>
      have ge : L ≤ L*b^i := Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)
      rw [pow_succ]
      refine (Nat.mul_le_mul_right _ ih).trans ?_
      unfold f
      rw [show L*b^(i+1) = b*(L*b^i) by rw [pow_succ]; ac_rfl]
      exact (bad _ ge).le
  exact (not_lt_of_ge (lower n)) small

theorem normalGenerators (fg : K.FG) :
    ∃ F : Set G, Test F ∧ Subgroup.closure F = K := by
  obtain ⟨s,hs,sf⟩ := (Subgroup.fg_iff K).mp fg
  refine ⟨closeTest (s : Set G),toTest sf,le_antisymm ?_ ?_⟩
  · exact (Subgroup.closure_le K).mpr (close_sub fun _ h =>
      (show Subgroup.closure (s : Set G) ≤ K from hs.le) (Subgroup.subset_closure h))
  rw [← hs]
  exact Subgroup.closure_mono subset_close

theorem pushAcross (hf : Test F) (hd : Test D) [K.Normal]
    (fk : Subgroup.closure F = K) :
    ∃ c : ℕ, ∀ n : ℕ, D * F^n ⊆ F^(c*n) * D := by
  let E := ⋃ t ∈ D, twist t F
  have ef : E.Finite := hd.fin.biUnion fun _ _ => hf.fin.image _
  have ek : E ⊆ (Subgroup.closure F : Set G) := by
    rw [fk]
    intro g hg
    obtain ⟨t,_,e⟩ := mem_iUnion₂.mp hg
    exact sub_twist (fun _ h => fk.le (Subgroup.subset_closure h)) (norm _) e
  obtain ⟨c,ec⟩ := hf.words ef ek
  refine ⟨c,?_⟩
  intro n g hg
  obtain ⟨t,ht,a,ha,rfl⟩ := mem_mul.mp hg
  have tc : twist t F ⊆ F^c := fun _ h => ec (mem_iUnion₂.mpr ⟨t,ht,h⟩)
  have u : MulAut.conj t a ∈ F^(c*n) := by
    rw [pow_mul]
    exact pow_subset_pow_left tc (twist_word t F n (mem_image_of_mem _ ha))
  simpa only [MulAut.conj_apply,inv_mul_cancel_right] using mul_mem_mul u ht

/-- The degree bound depends on the cosets, before seeing any finite
horizontal part of the test. -/
theorem relativePacking [Group.IsNilpotent K] [K.Normal] (fg : K.FG) (hd : Test D) :
    ∃ p : ℕ, ∀ B : Set G, B.Finite → B ⊆ D * (K : Set G) →
      ∃ R A S : Set G, Test R ∧ Test A ∧ Test S ∧ R ⊆ (K : Set G) ∧ A*A ⊆ R ∧
        R * B * R ⊆ S ∧ (A*S).ncard ≤ A.ncard * p := by
  obtain ⟨F,hf,fk⟩ := normalGenerators fg
  have sk : F ⊆ (K : Set G) := fun _ h => fk.le (Subgroup.subset_closure h)
  obtain ⟨c,cross⟩ := pushAcross hf hd fk
  let d := deg (Group.nilpotencyClass K) F.ncard
  have poly : Poly F 1 d := nil_poly hf.fin hf.one sk le_rfl
  let b := 5+4*c
  let P := 2*(2*b)^d
  refine ⟨P*D.ncard,?_⟩
  intro B hb sub
  let E := (D⁻¹ * B) ∩ (K : Set G)
  obtain ⟨l,le⟩ := hf.words ((hd.fin.inv.mul hb).inter_of_left (K : Set G))
    (by rw [fk]; exact inter_subset_right)
  obtain ⟨r,hr,growth⟩ := expandScale poly hf b (by unfold b; omega) l
  let A := F^r
  let R := F^(2*r)
  let S := F^(4*r) * D * F^(4*r)
  have er : E ⊆ R := le.trans (pow_subset_pow_right hf.one (by omega))
  have hr' := hf.pow (2*r)
  have br : B ⊆ R * D * R := by
    intro g hg
    obtain ⟨t,ht,k,hk,rfl⟩ := mem_mul.mp (sub hg)
    have e : k ∈ E := ⟨by simpa using mul_mem_mul (show t⁻¹ ∈ D⁻¹ from
      mem_inv.mpr (by simpa)) hg,hk⟩
    simpa using mul_mem_mul (mul_mem_mul hr'.one ht) (er e)
  refine ⟨R,A,S,hr',hf.pow _,(hf.pow _).sandwich hd,sub_pow sk _,?_,?_,?_⟩
  · unfold A R; rw [← pow_add,two_mul]
  · refine (mul_subset_mul_right (mul_subset_mul_left br)).trans ?_
    show R * (R * D * R) * R ⊆ S
    have e : R * R = F^(4*r) := by unfold R; rw [← pow_add]; congr 1; omega
    unfold S
    rw [← e]
    simp only [mul_assoc,Subset.rfl]
  have up : A * S ⊆ F^(b*r) * D := by
    unfold A S
    rw [mul_assoc _ D,← mul_assoc]
    refine (mul_subset_mul_left (cross (4*r))).trans ?_
    rw [← mul_assoc,← pow_add,← pow_add,show r+4*r+c*(4*r) = b*r by unfold b; ring]
  have v := (hf.pow (b*r)).fin
  calc
    _ ≤ (F^(b*r) * D).ncard := ncard_le_ncard up (v.mul hd.fin)
    _ ≤ (F^(b*r)).ncard * D.ncard := ncard_mul_le v hd.fin
    _ ≤ ((F^r).ncard * P) * D.ncard := Nat.mul_le_mul_right _ growth
    _ = _ := Nat.mul_assoc _ _ _

namespace Locality

variable (L : Locality G X)

theorem ball_bound (hs : S.Finite) (x : X) : AtMost (tube S {x}) S.ncard := by
  have h : AtMost ({x} : Set X) 1 := ⟨finite_singleton x,(ncard_singleton _).le⟩
  simpa only [Nat.mul_one] using h.tube hs

def Palette (K : Subgroup G) (D : Set G) (m : ℕ) :=
  ∀ B : Set G, B.Finite → B ⊆ D * (K : Set G) → ∃ f : X → Fin m, L.Fib f ∧
    (∀ x g, g ∈ B → f x = f (g • x) → g ∈ K) ∧
    ∃ d, ∀ j, Small B {x | f x = j} d

/-- Projection can be recovered from a monochromatic edge on a free
model. We also retain the uniform finite bound for horizontal covers. -/
theorem palette [IsCancelSMul G X] [Group.IsNilpotent K] [K.Normal]
    (fg : K.FG) (hd : Test D) : ∃ m, L.Palette K D (m+1) := by
  obtain ⟨m,h⟩ := relativePacking fg hd
  refine ⟨m,?_⟩
  intro B hb sub
  obtain ⟨R,A,S,hr,ha,hs,rk,sep,inc,pack⟩ := h B hb sub
  obtain ⟨Z,_,z,ind,cov⟩ := L.net hr L.full
  have bound (x) (_hx : x ∈ Z) : AtMost {y | y ∈ Z ∧ Adj S x y} m := by
    have fin := (ball_bound hs.fin x).1
    exact ⟨fin.subset (fun _ h => ⟨x,rfl,h.2.1⟩),
      ind.count (fun _ h => h.1) A S ha hs sep x (fun _ h => h.2.1) pack⟩
  obtain ⟨c,hc,good⟩ := L.color hs z bound
  let Y (j : Fin (m+1)) := Z ∩ {x | c x = j}
  have my (j) : L.good (tube R (Y j)) := L.nearby hr.fin (L.both z (hc j))
  have cover (x : X) : ∃ j, x ∈ tube R (Y j) := by
    obtain ⟨w,hw,e⟩ := cov (mem_univ x)
    exact ⟨c w,w,⟨hw,rfl⟩,e⟩
  have agree {j : Fin (m+1)} {a b x y : X} (h1 : a ∈ Y j) (h2 : b ∈ Y j)
      (e1 : Step R a x) (e2 : Step R b y) (e : Step B x y) : a = b := by
    have ab : Step S a b := (((e2.symm hr).comp e).comp e1).mono inc
    exact by_contra fun ne => good _ h1.1 _ h2.1 ⟨ab,ne⟩ (h1.2.trans h2.2.symm)
  obtain ⟨f,mf,mem⟩ := L.chooseCover my cover
  refine ⟨f,mf,?_,R.ncard,?_⟩
  · intro x g hg eq
    have u : (g • x) ∈ tube R (Y (f x)) := by rw [eq]; exact mem _
    obtain ⟨a,ha',e1⟩ := mem x
    obtain ⟨b,hb',e2⟩ := u
    obtain rfl := agree ha' hb' e1 e2 ⟨g,hg,rfl⟩
    obtain ⟨k,hk,ek⟩ := e2.comp (e1.symm hr)
    rw [← IsCancelSMul.right_cancel k g x ek]
    exact sub_mul rk rk hk
  intro j
  have inside : {x | f x = j} ⊆ tube R (Y j) := fun x hx =>
    (show f x = j from hx) ▸ mem x
  suffices Small B (tube R (Y j)) R.ncard from this.sub Subset.rfl inside
  apply small_of_points
  rintro x ⟨w,hw,e⟩
  refine (ball_bound hr.fin w).sub ?_
  intro y p
  change Reach B (tube R (Y j)) x y at p
  refine ⟨w,rfl,p.propagate (P := Step R w) e ?_⟩
  rintro a b _ wa ab ⟨v,hv,vb⟩
  rwa [agree hw hv wa vb ab]

end Locality

end Weiss.Window
end
end
