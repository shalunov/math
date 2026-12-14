module

public import BorelProof.Kernel
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Exterior colors, projected stabilizers and control inside a chart
-/

/-! ## CV -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

def tower : ℕ → ℕ
  | 0 => 16
  | n+1 => 2^(tower n / 2)

theorem tower_min (n : ℕ) : 16 * 2^n ≤ tower n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tower,show 16 = 2^4 by decide,← pow_add]
    have h := power_two_bound n
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sq_le_two_pow (n : ℕ) (h : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ 2 n]; nlinarith

theorem tower_fit (d e : ℕ) :
    ∃ m, colors ((3^(m+1)*d)^e) ≤ tower m := by
  let n := 16*(d+e+10)
  let k := (2*(n+4)+d)*(e*4)
  let a := (3^(n+4)*d)^e
  have ha : a^4 ≤ 2^k := by
    unfold a k
    rw [← pow_mul, pow_mul 2 _ (e*4), pow_add 2 (2*(n+4)) d, pow_mul 2 2 (n+4)]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (n+4))
      (Nat.le_of_succ_le (power_two_bound _))) _
  have kin : k+2 ≤ tower n / 2 := by
    have e' : 16*e ≤ n := by unfold n; omega
    have d' : d+8 ≤ n := by unfold n; omega
    have h : k ≤ 3*n*n := by
      unfold k
      exact Nat.mul_le_mul (by omega) (by omega)
    have p := sq_le_two_pow n (by omega)
    have u := tower_min n
    have v : 0 < 2^n := pow_pos (by decide) _
    rw [sq] at p
    rw [Nat.mul_assoc] at h
    omega
  have inn : a^4+1 ≤ tower (n+1)/2 := by
    rw [tower]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) kin
    rw [pow_add] at h
    have k' : 0 < 2^k := pow_pos (by decide) _
    omega
  have mid : bits a ≤ tower (n+2)/2 := by
    rw [tower]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) inn
    rw [pow_succ] at h
    unfold bits
    omega
  refine ⟨n+3,?_⟩
  change colors a ≤ 2^(tower (n+2)/2)
  exact Nat.pow_le_pow_right (by decide) mid

variable {I J : Type*} {m n : ℕ} [MeasurableSpace X] {f : X → I}

theorem Fibers.cast {f : X → Fin m} (hf : Fibers f) (le : m ≤ n) :
    ∃ g : X → Fin n, Fibers g ∧ ∀ x y, g x = g y ↔ f x = f y :=
  ⟨_,hf.map (Fin.castLEEmb le), fun _ _ => (Fin.castLEEmb le).injective.eq_iff⟩

theorem reduce_once {f : X → Fin (tower (n+1))} (hf : Fibers f)
    {s : X → X} (hs : Measurable s) :
    ∃ g : X → Fin (tower n), Fibers g ∧
      (∀ x, g x = g (s x) → f x = f (s x)) ∧
      (∀ x y, f x = f y → f (s x) = f (s y) → g x = g y) := by
  have h : 0 < tower n / 2 := by
    have := tower_min n
    have : 0 < 2^n := pow_pos (by decide) _
    omega
  obtain ⟨t,good⟩ := mask_reduction (show tower (n+1) ≤ 2 ^ (tower n/2) from le_rfl) h 1
  let m (x : X) := t (f x) {f (s x)}
  have hm : Fibers m := (hf.pair (hf.comp hs)).map (fun z => t z.1 {z.2})
  obtain ⟨g,b,eq⟩ := hm.cast (show (tower n / 2 * 2)^1 ≤ tower n by rw [pow_one]; omega)
  refine ⟨g,b,?_,?_⟩
  · intro x u
    exact good _ _ {f (s x)} {f (s (s x))} (ncard_singleton _).le (ncard_singleton _).le
      (mem_singleton _) ((eq _ _).mp u)
  · intro x y h₁ h₂
    apply (eq _ _).mpr
    unfold m
    rw [h₁,h₂]

theorem cv (ha : BorelAction G X) (t : G) {f : X → Fin (tower m)} (hf : Fibers f) :
    ∃ g : X → Fin 16, Fibers g ∧
      (∀ x, g x = g (t • x) → f x = f (t • x)) ∧
      (∀ x y, (∀ i : ℕ, i ≤ m → f (t^i • x) = f (t^i • y)) → g x = g y) := by
  induction m with
  | zero =>
    exact ⟨f,hf,fun _ h => h,fun _ _ h => by have u := h 0 le_rfl; rw [pow_zero,one_smul,one_smul] at u; exact u⟩
  | succ m ih =>
    obtain ⟨u,bu,sep,ctrl⟩ := reduce_once hf (ha t)
    obtain ⟨g,bg,ok,useg⟩ := ih bu
    refine ⟨g,bg,fun x e => sep x (ok x e),?_⟩
    intro x y h
    apply useg
    intro i hi
    apply ctrl _ _ (h i (by omega))
    simpa only [pow_succ', mul_smul] using h (i+1) (by omega)

end Weiss
namespace Weiss
open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {F E C : Set G} {K : Subgroup G} {t : G} {q m n : ℕ}

def sweep (t : G) (S : Set G) : ℕ → Set G
  | 0 => S
  | n+1 => Frame t (sweep t S n)

theorem Test.sweep (h : Test S) (t : G) (n : ℕ) : Test (Weiss.sweep t S n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.frame _

theorem sweep_count (h : Test S) (t : G) (n : ℕ) :
    (sweep t S n).ncard ≤ 3^n * S.ncard := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep,pow_succ',Nat.mul_assoc]
    exact (frame_count (h.sweep t n).fin).trans (Nat.mul_le_mul_left _ ih)

theorem sweep_sub [K.Normal] (s : S ⊆ (K : Set G)) (t : G) (n : ℕ) :
    sweep t S n ⊆ (K : Set G) := by
  induction n with
  | zero => exact s
  | succ n ih => exact frame_sub (by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _) ih

theorem twist_closure (s : E ⊆ (Subgroup.closure F : Set G)) (t : G) :
    twist t E ⊆ (Subgroup.closure (twist t F) : Set G) := by
  rintro _ ⟨a,ha,rfl⟩
  have h : Subgroup.closure F ≤ (Subgroup.closure (twist t F)).comap
      (MulAut.conj t).toMonoidHom :=
    (Subgroup.closure_le _).mpr (fun _ b => Subgroup.subset_closure
      (mem_image_of_mem (MulAut.conj t) b))
  exact h (s ha)

theorem frame_closure (s : E ⊆ (Subgroup.closure F : Set G)) (t : G) :
    Frame t E ⊆ (Subgroup.closure (Frame t F) : Set G) :=
  union_subset (union_subset
    (fun _ h => Subgroup.closure_mono frame_inclusion (s h))
    (fun _ h => Subgroup.closure_mono (show twist t F ⊆ Frame t F from
      fun _ u => .inl (.inr u)) (twist_closure s t h)))
    (fun _ h => Subgroup.closure_mono subset_union_right (twist_closure s t⁻¹ h))

theorem sweep_closure (s : E ⊆ (Subgroup.closure F : Set G)) (t : G) (n : ℕ) :
    sweep t E n ⊆ (Subgroup.closure (sweep t F n) : Set G) := by
  induction n with
  | zero => exact s
  | succ n ih => exact frame_closure ih t

theorem Step.sweep (s : Step S x y) (t : G) (hm : m ≤ n) :
    Step (Weiss.sweep t S n) (t^m • x) (t^m • y) := by
  induction n generalizing m with
  | zero => simpa [show m = 0 by omega,Weiss.sweep] using s
  | succ n ih =>
    cases m with
    | zero => exact (ih (show 0 ≤ n by omega)).mono frame_inclusion
    | succ m =>
      rw [pow_succ',mul_smul,mul_smul]
      exact ((ih (show m ≤ n by omega)).twist t).mono (fun _ h => .inl (.inr h))

variable [Countable G] [MeasurableSpace X] [StandardBorelSpace X]

omit [StandardBorelSpace X] in
theorem class_palette (ha : BorelAction G X)
    {R : X → X → Prop} (hr : BorelRel R) (equ : Equivalence R)
    (sub : ∀ x y, R x y → Orbit G x y)
    {f : X → Fin m} (hf : Fibers f) :
    ∃ g : X → Fin m, Fibers g ∧ (∀ x y, R x y → g x = g y) ∧
      ∀ x, ∃ y, R x y ∧ g x = f y := by
  let C (x : X) := {i : Fin m | ∃ y, R x y ∧ f y = i}
  have hC : Fibers C := by
    intro A
    have p (i) : Borel (fun x => i ∈ C x) :=
      ha.ex_orbit (p := fun x y => R x y ∧ f y = i) measurable_id
        (Borel.and hr ((hf i).comp measurable_snd)) (fun x y h => sub x y h.1)
    exact (borel_all fun i => (p i).iff (borel_const (i ∈ A))).congr fun _ => Set.ext_iff.symm
  have nonempty (x : X) : (C x).Nonempty := ⟨f x,x,equ.refl x,rfl⟩
  by_cases h : Nonempty X
  · let pick (A : Set (Fin m)) := if k : A.Nonempty then k.choose else f h.some
    refine ⟨_,hC.map pick,?_,?_⟩
    · intro x y hxy
      have eq : C x = C y := by
        ext i
        exact ⟨fun ⟨z,hz,e⟩ => ⟨z,equ.trans (equ.symm hxy) hz,e⟩,
          fun ⟨z,hz,e⟩ => ⟨z,equ.trans hxy hz,e⟩⟩
      exact congrArg pick eq
    · intro x
      have q : pick (C x) ∈ C x := by
        unfold pick
        rw [dite_eq_left (nonempty x)]
        exact (nonempty x).choose_spec
      obtain ⟨y,u,e⟩ := q
      exact ⟨y,u,e.symm⟩
  exact ⟨f,hf,fun x => False.elim (h ⟨x⟩),fun x => False.elim (h ⟨x⟩)⟩

end Weiss
end
end

/-! ## Class -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {F E C : Set G} {K : Subgroup G} {t : G} {q m n : ℕ}
variable [Countable G] [MeasurableSpace X] [StandardBorelSpace X]

theorem reach_palette (ha : BorelAction G X) (hs : Test S)
    (ma : MeasurableSet A) (small : Small S A D) {f : X → Fin m} (hf : Fibers f) :
    ∃ g : X → Fin m, Fibers g ∧
      (∀ x ∈ A, ∀ y ∈ A, Step S x y → g x = g y) ∧
      ∀ x, ∃ y, Step (S^D) x y ∧ g x = f y := by
  let R (x y : X) := x = y ∨ Reach S A x y
  have hR : BorelRel R := Borel.or borel_equal (ha.reach S ma)
  have eq : Equivalence R := by
    refine ⟨fun _ => .inl rfl,?_,?_⟩
    · rintro _ _ (h|h)
      · exact .inl h.symm
      · exact .inr (h.symm hs)
    · rintro _ _ _ (rfl|h) k
      · exact k
      rcases k with rfl|k
      · exact .inr h
      exact .inr (h.trans k)
  have vis : ∀ x y, R x y → Step (S^D) x y := by
    rintro x y (rfl|u)
    · exact (hs.pow _).refl x
    exact small.step hs u
  obtain ⟨g,mg,same,hit⟩ := class_palette ha hR eq (fun x y h => (vis x y h).orbit) hf
  refine ⟨g,mg,fun x hx y hy e => same x y (.inr ((Reach.refl hx).tail e hy)),fun x => ?_⟩
  obtain ⟨y,h,e⟩ := hit x
  exact ⟨_,vis x y h,e⟩

theorem block_cells [K.Normal] (ha : BorelAction G X) (hs : Test S) (sk : S ⊆ (K : Set G))
    (ma : MeasurableSet A) (small : Small S A D) {f : X → Fin m} (hf : Fibers f)
    (good : Blocks K t (twist t⁻¹ (S^D) * (S^D)) f) :
    ∃ g : X → Fin m, Fibers g ∧
      (∀ x ∈ A, ∀ y ∈ A, Step S x y → g x = g y) ∧
      ∀ x, g x = g (t • x) → Step (K : Set G) x (t • x) := by
  obtain ⟨g,mg,same,hit⟩ := reach_palette ha hs ma small hf
  obtain ⟨C,_,sc,c⟩ := good
  refine ⟨_,mg,same,fun x e => ?_⟩
  obtain ⟨u,pu,eu⟩ := hit x
  obtain ⟨v,pv,ev⟩ := hit (t • x)
  have r := pv.twist t⁻¹
  rw [inv_smul_smul] at r
  have k := c u v (r.comp (pu.symm (hs.pow _))) (eu.symm.trans (e.trans ev))
  have kt := pu.symm (hs.pow _)
  have con : t ∈ Subgroup.normalizer K := by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _
  exact ((kt.twist t).comp (k.comp pu)).mono (sub_mul (sub_twist (sub_pow sk _) con)
    (sub_mul sc (sub_pow sk _)))

end Weiss
end
end

/-! ## Exterior -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {F E C : Set G} {K : Subgroup G} {t : G} {q m n : ℕ}
variable [Countable G] [MeasurableSpace X] [StandardBorelSpace X]

def Exterior (K : Subgroup G) (t : G) (E T : Set G) (X : Type*) [MulAction G X]
    [MeasurableSpace X] (q : ℕ) :=
  ∃ W : Fin q → Set X, ∃ d, (∀ j, MeasurableSet (W j) ∧ Small T (W j) d) ∧
    ∃ f : X → Fin 16, Fibers f ∧
      ∀ x ∈ remaining univ W, ∀ y ∈ remaining univ W,
        f x = f y → Step E x (t⁻¹ • y) → Step (K : Set G) x y

theorem cells_cv (ha : BorelAction G X)
    {W : Fin q → Set X} (hw : Barrier (sweep t E m)
      (closeTest (((singleMove t)^(m+1))⁻¹ * T * ((singleMove t)^(m+1)))) D univ W)
    (he : Test E) (ek : E ⊆ (K : Set G)) [K.Normal]
    {f : X → Fin (tower m)} (hf : Fibers f)
    (good : Blocks K t (twist t⁻¹ ((sweep t E m)^D) * ((sweep t E m)^D)) f) :
    Exterior K t E T X q := by
  let Q := (singleMove t)^(m+1)
  have hQ := (singleMove_test t).pow (m+1)
  let V (j : Fin q) := tube Q (W j)
  have avoid (x : X) (hx : x ∈ remaining univ V) (a : G) (u : a ∈ Q) :
      (a • x) ∈ remaining univ W := by
    exact remaining_iff.mpr ⟨mem_univ _, fun j h => (remaining_iff.mp hx).2 j
      ⟨_,h,_,hQ.inv u,inv_smul_smul _ _⟩⟩
  have meas : MeasurableSet (remaining univ W) :=
    MeasurableSet.univ.diff (MeasurableSet.iUnion hw.measurable)
  obtain ⟨u,mu,same,sep⟩ := block_cells ha (he.sweep t m) (sweep_sub ek t m) meas hw.rest hf good
  obtain ⟨g,mg,back,fwd⟩ := cv ha t mu
  refine ⟨V,Q.ncard * D,fun j => ⟨ha.tube _ (hw.measurable j),
    (hw.cut j).lift_sub hQ.fin subset_close Subset.rfl⟩, g,mg,?_⟩
  intro x hx y hy eq step
  have hxy : g x = g (t⁻¹ • y) := by
    apply fwd
    intro i hi
    have hi' : t^i ∈ (singleMove t)^m := pow_subset_pow_right (singleMove_test t).one hi
      (pow_mem_pow (show t ∈ singleMove t from .inl rfl))
    have a : t^i ∈ Q := pow_subset_pow_right (singleMove_test t).one (Nat.le_succ _) hi'
    have b : t^i * t⁻¹ ∈ Q := by
      unfold Q
      rw [pow_succ]
      exact mul_mem_mul hi' (.inr (.inl rfl))
    have c := avoid y hy _ b
    rw [mul_smul] at c
    exact same _ (avoid x hx _ a) _ c (step.sweep t hi)
  have h : Step (K : Set G) (t⁻¹ • y) y := by
    have u : g (t⁻¹ • y) = g (t • t⁻¹ • y) := by rw [smul_inv_smul,← eq,← hxy]
    have a := sep _ (back _ u)
    rwa [smul_inv_smul] at a
  exact (h.comp step).mono (sub_mul Subset.rfl ek)

theorem nil_exterior [K.Normal] [Group.IsNilpotent K] (ha : BorelAction G X)
    (hf : Test F) (fk : F ⊆ (K : Set G)) (t : G) :
    ∃ q, ∀ E : Set G, Test E → E ⊆ (Subgroup.closure F : Set G) →
      ∀ T : Set G, Test T → Exterior K t E T X q := by
  obtain ⟨e,he⟩ := degree_exists (Group.nilpotencyClass K)
  let d := 4+F.ncard
  obtain ⟨m,budget⟩ := tower_fit d e
  have kernel := nil_kernel ha (hf.sweep t m) (sweep_sub fk t m)
  refine ⟨packingConstant (deg (Group.nilpotencyClass K) (sweep t F m).ncard)+1,?_⟩
  intro E hE ef T ht
  have ek : E ⊆ (K : Set G) := fun _ h => (Subgroup.closure_le K).mpr fk (ef h)
  have se := sweep_closure ef t m
  have hQ := ((singleMove_test t).pow (m+1)).fin
  obtain ⟨D,W,b⟩ := kernel _ (hE.sweep t m) se _
    (toTest ((hQ.inv.mul ht.fin).mul hQ)) (fun _ _ => Subgroup.mem_top _)
  have hs := ((hE.sweep t m).pow D)
  have s := sub_pow se D
  have sm : (sweep t E m)^D ⊆ (Subgroup.closure (sweep t F (m+1)) : Set G) :=
    fun _ h => Subgroup.closure_mono frame_inclusion (s h)
  have st : twist t⁻¹ ((sweep t E m)^D) ⊆ (Subgroup.closure (sweep t F (m+1)) : Set G) :=
    fun _ h => frame_closure s t (.inr h)
  have ct : (sweep t F (m+1)).ncard ≤ 3^(m+1)*d :=
    (sweep_count hf _ _).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have md : 4 ≤ 3^(m+1)*d :=
    (Nat.le_add_right 4 _).trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  obtain ⟨f,mf,C,hc,sc,ok⟩ := nil_palette ha he (hf.sweep t (m+1)) (sweep_sub fk t _)
    md ct ((hs.twist t⁻¹).fin.mul hs.fin) (sub_mul st sm)
    (show t ∈ Subgroup.normalizer K by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _)
  obtain ⟨g,mg,eq⟩ := mf.cast budget
  exact cells_cv ha b hE ek mg ⟨C,hc,sc,fun x y a k => ok x y a ((eq x y).mp k)⟩

end Weiss
end
end

/-! ## FG -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise
open Subgroup commutatorElement
variable {G P : Type*} [Group G] [Group P]
variable {K H : Subgroup G} {F U V : Set G} {a b c : G} {n : ℕ}

theorem fg_image (f : G →* P) (h : H.FG) : (H.map f).FG := by
  obtain ⟨A,rfl,ha⟩ := (Subgroup.fg_iff H).mp h
  exact (Subgroup.fg_iff _).mpr ⟨f '' A,(MonoidHom.map_closure f A).symm,ha.image _⟩

theorem fg_from_image (f : G →* P) (h : (H.map f).FG) (k : (H ⊓ f.ker).FG) : H.FG := by
  obtain ⟨A,e,ha⟩ := (Subgroup.fg_iff _).mp h
  have sa : A ⊆ f '' (H : Set G) := fun _ hx =>
    (show closure A ≤ H.map f from e.le) (subset_closure hx)
  obtain ⟨B,sb,hb,eb⟩ := ha.exists_subset_finite_image_eq sa
  have eq : (closure B).map f = H.map f := by rw [MonoidHom.map_closure,eb,e]
  have lo : closure B ≤ H := (closure_le _).mpr sb
  have same : H = closure B ⊔ (H ⊓ f.ker) := by
    refine le_antisymm ?_ (sup_le lo inf_le_left)
    intro a h
    have m : f a ∈ (closure B).map f := by rw [eq]; exact ⟨a,h,rfl⟩
    obtain ⟨b,hb',p⟩ := m
    have u : a*b⁻¹ ∈ H ⊓ f.ker := ⟨H.mul_mem h (H.inv_mem (lo hb')),
      by change f (a * b⁻¹) = 1; rw [map_mul,map_inv,p,mul_inv_cancel]⟩
    have v : a*b⁻¹*b ∈ closure B ⊔ (H ⊓ f.ker) :=
      (closure B ⊔ (H ⊓ f.ker)).mul_mem ((show H ⊓ f.ker ≤ _ from le_sup_right) u) ((show closure B ≤ _ from le_sup_left) hb')
    rwa [inv_mul_cancel_right] at v
  exact same.symm ▸ (show (closure B ⊔ (H ⊓ f.ker)).FG from
    (show (closure B).FG from (Subgroup.fg_iff _).mpr ⟨B,rfl,hb⟩).sup k)

theorem fg_comm {A : Type*} [CommGroup A] [Group.FG A] (H : Subgroup A) : H.FG := by
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr
    (GroupFG.iff_add_fg.mp inferInstance)
  rw [Subgroup.fg_iff_add_fg, ← AddSubgroup.toIntSubmodule_toAddSubgroup H.toAddSubgroup,
      ← Submodule.fg_iff_addSubgroup_fg]
  exact (isNoetherian_of_isNoetherianRing_of_finite ℤ (Additive A)).noetherian _

theorem fg_commutator [Group.FG G] (h : (H ⊓ _root_.commutator G).FG) : H.FG := by
  let f : G →* Abelianization G := Abelianization.of
  have : Group.FG (Abelianization G) :=
    Group.fg_of_surjective (f := f) (QuotientGroup.mk_surjective : Function.Surjective
      (QuotientGroup.mk : G → G ⧸ _root_.commutator G))
  refine fg_from_image f (fg_comm _) ?_
  rwa [show f.ker = _root_.commutator G from Abelianization.ker_of _]

def Corral (F : Set G) (K : Subgroup G) (a b : G) :=
  ∀ y ∈ closure F, conjBy (corr a b) y ∈ K

theorem Corral.swap (h : Corral F K a b) : Corral F K b a := by
  intro y hy
  rw [show conjBy (corr b a) y = (conjBy (corr a b) y)⁻¹ by unfold corr conjBy; group]
  exact K.inv_mem (h y hy)

theorem Corral.mul (h : Corral F K a c) (k : Corral F K b c)
    (hb : b ∈ closure F) : Corral F K (a*b) c := by
  intro y hy
  rw [show conjBy (corr (a*b) c) y =
    conjBy (corr a c) (b*y) * conjBy (corr b c) y by unfold corr conjBy; group]
  exact K.mul_mem (h _ ((closure F).mul_mem hb hy)) (k _ hy)

theorem corral_words (hf : Test F) (h : ∀ a ∈ F, Corral F K a b)
    (ha : a ∈ closure F) : Corral F K a b := by
  obtain ⟨i,hi⟩ := hf.word ha
  clear ha
  induction i generalizing a with
  | zero => rw [pow_zero,mem_one] at hi; rw [hi]; exact h _ hf.one
  | succ i ih =>
    rw [pow_succ] at hi
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hi
    exact (ih hu).mul (h _ hv) (subset_closure hv)

theorem derived_capture (hf : Test F) (sf : F ⊆ (Upper K (n+1) : Set G)) :
    ∃ V : Set G, Test V ∧ V ⊆ (Upper K n : Set G) ∧
      (_root_.commutator (closure F)).map (closure F).subtype ≤ closure V := by
  have sk : F ⊆ (K : Set G) := fun _ h => upper_sub K _ (sf h)
  obtain ⟨W,hw,_,sw,_,good⟩ := conjugates hf.fin hf.one sk (corrections_fin hf.fin hf.fin)
    (corrections_one hf.one hf.one) (corrections_sub sf sk)
  let V := closeTest W
  have gen : ∀ a ∈ F, ∀ b ∈ F, Corral F (closure V) a b := by
    intro a ha b hb y hy
    obtain ⟨i,hi⟩ := hf.word hy
    exact (Subgroup.closure_mono (show W ⊆ V from subset_close))
      (Test.pow_closure W _ (good _ (corrections_mem ha hb) _ _ hi))
  have allw : ∀ a ∈ closure F, ∀ b ∈ closure F, Corral F (closure V) a b := by
    intro a ha b hb
    exact corral_words hf (fun x hx => (corral_words hf (fun y hy => (gen x hx y hy).swap) hb).swap) ha
  refine ⟨V,toTest hw,close_sub sw,?_⟩
  rw [commutator_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨_,⟨a,b,rfl⟩,rfl⟩
  have m := allw _ (a⁻¹).property _ (b⁻¹).property 1 (closure F).one_mem
  rw [commutatorElement_def]
  change ((a : G) * b * (a : G)⁻¹ * (b : G)⁻¹) ∈ closure V
  simpa only [conjBy,corr,inv_one,one_mul,mul_one,Subgroup.coe_inv,inv_inv] using m

theorem fg_pull {P : Subgroup G} {N : Subgroup P} (h : (N.map P.subtype).FG) :
    N.FG := by
  apply fg_from_image P.subtype h
  rw [(MonoidHom.ker_eq_bot_iff _).mpr P.subtype_injective,inf_bot_eq]
  exact Subgroup.FG.bot

theorem nil_sub_fg (hf : Test F) (sf : F ⊆ (Upper K n : Set G)) (inc : H ≤ closure F) :
    H.FG := by
  induction n generalizing H F with
  | zero =>
    rw [upper_zero] at sf
    have h := inc.trans ((closure_le _).mpr sf)
    rw [le_bot_iff.mp h]
    exact Subgroup.FG.bot
  | succ n ih =>
    obtain ⟨V,hv,sv,ll⟩ := derived_capture hf sf
    have h : Group.FG (closure F) :=
      (Group.fg_iff_subgroup_fg _).mpr ((Subgroup.fg_iff _).mpr ⟨F,rfl,hf.fin⟩)
    have p : (H.subgroupOf (closure F)).FG := by
      apply fg_commutator
      apply fg_pull
      exact ih hv sv ((Subgroup.map_mono inf_le_right).trans ll)
    have v := fg_image (closure F).subtype p
    rwa [Subgroup.subgroupOf_map_subtype,inf_eq_left.mpr inc] at v

theorem nil_all_subgroups_fg (P : Type*) [Group P] [Group.IsNilpotent P] [Group.FG P]
    (H : Subgroup P) : H.FG := by
  obtain ⟨A,hA,a⟩ := (Group.fg_iff (G := P)).mp inferInstance
  have u : Group.IsNilpotent (⊤ : Subgroup P) := inferInstance
  apply nil_sub_fg (K := ⊤) (n := Group.nilpotencyClass (⊤ : Subgroup P)) (toTest a)
  · rw [upper_full]; exact fun _ _ => mem_top _
  exact (show H ≤ closure A by rw [hA]; exact le_top).trans (closure_mono subset_close)

end Weiss
end
end

/-! ## Caps -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {K H : Subgroup G} {F E U' V : Set G} {q m n : ℕ}

def Envelope (K : Subgroup G) (A : Set G) :=
  ∃ L F : Set G, L.Finite ∧ Test F ∧ F ⊆ (K : Set G) ∧ A ⊆ Factored L F

def BoundedBy (K : Subgroup G) (A : Set G) := Envelope K A ∧ Envelope K A⁻¹

theorem Envelope.of_fin (h : S.Finite) : Envelope K S :=
  ⟨S,1,h,Test.unit _,fun _ hg => mem_one.mp hg ▸ K.one_mem,
    fun g hg => mem_mul.mpr ⟨g,hg,1,Subgroup.one_mem _,mul_one _⟩⟩

theorem BoundedBy.of_fin (h : S.Finite) : BoundedBy K S :=
  ⟨.of_fin h,.of_fin h.inv⟩

theorem Envelope.sub (h : Envelope K S) (sub : T ⊆ S) : Envelope K T :=
  let ⟨L,F,hl,hf,sk,v⟩ := h; ⟨L,F,hl,hf,sk,sub.trans v⟩

theorem BoundedBy.sub (h : BoundedBy K S) (sub : T ⊆ S) : BoundedBy K T :=
  ⟨h.1.sub sub,h.2.sub (fun _ hx => mem_inv.mpr (sub (mem_inv.mp hx)))⟩

theorem BoundedBy.inv (h : BoundedBy K S) : BoundedBy K S⁻¹ :=
  ⟨h.2,by rw [inv_inv]; exact h.1⟩

theorem Envelope.union (h : Envelope K S) (k : Envelope K T) :
    Envelope K (S ∪ T) := by
  obtain ⟨L,F,hl,hf,sk,v⟩ := h
  obtain ⟨U,E,hu,he,ek,w⟩ := k
  exact ⟨L ∪ U, F ∪ E,hl.union hu,hf.union he,union_subset sk ek,
    union_subset (v.trans (mul_subset_mul subset_union_left
      (Subgroup.closure_mono subset_union_left)))
      (w.trans (mul_subset_mul subset_union_right
        (Subgroup.closure_mono subset_union_right)))⟩

theorem BoundedBy.union (h : BoundedBy K S) (k : BoundedBy K T) :
    BoundedBy K (S ∪ T) :=
  ⟨h.1.union k.1,(h.2.union k.2).sub (fun _ hx => mem_inv.mp hx)⟩

theorem Envelope.mul [K.Normal] (h : Envelope K S) (k : Envelope K T) :
    Envelope K (S*T) := by
  obtain ⟨L,F,hl,hf,sk,v⟩ := h.union k
  obtain ⟨E,he,ek,w⟩ := factor_word F L hf.fin hl sk
    (by rw [Subgroup.normalizer_eq_top]; exact fun _ _ => Subgroup.mem_top _)
  have one : (1 : Set G) ⊆ Subgroup.closure F := by
    intro g hg
    rw [mem_one.mp hg]
    exact Subgroup.one_mem _
  refine ⟨L*L,E,hl.mul hl,he,ek,?_⟩
  have sub := w 1 (S ∪ T) one v
  rw [localT,one_mul,mul_one,mul_one] at sub
  exact (mul_subset_mul subset_union_left subset_union_right).trans sub

theorem BoundedBy.mul [K.Normal] (h : BoundedBy K S) (k : BoundedBy K T) :
    BoundedBy K (S*T) :=
  ⟨h.1.mul k.1,by rw [mul_inv_rev]; exact k.2.mul h.2⟩

def kernelCaps (K : Subgroup G) [K.Normal] : Caps G :=
  ⟨BoundedBy K,fun h => .of_fin h,fun h k => h.union k,fun h k => h.mul k⟩

theorem BoundedBy.pow [K.Normal] (h : BoundedBy K S) (m : ℕ) :
    BoundedBy K (S^m) := (kernelCaps K).pow h _

theorem BoundedBy.close (h : BoundedBy K S) : BoundedBy K (closeTest S) := by
  have i : BoundedBy K 1 := .of_fin (Test.unit G).fin
  exact (i.union (h.union h.inv)).sub (fun _ g => g)

theorem BoundedBy.closure (hf : Test F) (sk : F ⊆ (K : Set G)) :
    BoundedBy K (Subgroup.closure F : Set G) := by
  have e : Envelope K (Subgroup.closure F : Set G) :=
    ⟨1,F,(Test.unit _).fin,hf,sk,by rw [Factored,one_mul]⟩
  exact ⟨e,e.sub (fun x hx => (by change x ∈ Subgroup.closure F; simpa only [inv_inv] using (Subgroup.closure F).inv_mem (show _ ∈ Subgroup.closure F from mem_inv.mp hx)))⟩

end Weiss
end
end

/-! ## Chart -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {K H : Subgroup G} {F E U' V : Set G} {q m n : ℕ}

open Subgroup
variable {P Q : Type*} [Group P] [Group Q]

structure Chart (K : Subgroup G) (Y : Set X) (Q : Type*) [Group Q] where
  L : Subgroup G
  δ : G → Q
  one : δ 1 = 1
  mul : ∀ a ∈ L, ∀ b ∈ L, δ (a*b) = δ a * δ b
  ker : ∀ k ∈ K, k ∈ L ∧ δ k = 1
  stay : ∀ x ∈ Y, ∀ g : G, g • x ∈ Y → g ∈ L
  stab : ∀ x ∈ Y, ∀ g : G, g • x = x → δ g = 1
  pinch : ∀ g ∈ L, δ g = 1 → ∃ k ∈ K, ∀ x ∈ Y, g • x = k • x
  rep : Q → G
  r1 : rep 1 = 1
  sect : ∀ p, rep p ∈ L ∧ δ (rep p) = p

def Pin (π : G →* P) (R : Finset G) (x : X) :=
  (∀ r ∈ Subgroup.closure (R : Set G), r • x = x) ∧
  (∀ g : G, g • x = x → π g ∈ Subgroup.closure (π '' (R : Set G)))

theorem pin_measurable [MeasurableSpace X] [StandardBorelSpace X] [Countable G]
    (ha : BorelAction G X) (π : G →* P) (R : Finset G) :
    MeasurableSet {x : X | Pin π R x} := by
  have m : ∀ g : G, Borel (fun x : X => g • x = x) :=
    fun g => borel_equal.pull (ha g) measurable_id
  exact (borel_all (fun g : G => (borel_const (g ∈ Subgroup.closure (R : Set G))).imp (m g))).and
    (borel_all (fun g : G => (m g).imp (borel_const (π g ∈ Subgroup.closure (π '' (R : Set G))))))

theorem pin_cover [Group.IsNilpotent P] [Group.FG P] (π : G →* P) (x : X) :
    ∃ R : Finset G, Pin π R x := by
  let U := MulAction.stabilizer G x
  obtain ⟨A,hA,fa⟩ := (Subgroup.fg_iff _).mp (nil_all_subgroups_fg P (U.map π))
  have sa : A ⊆ π '' (U : Set G) :=
    fun _ h => (show closure A ≤ U.map π from hA.le) (subset_closure h)
  obtain ⟨B,sb,fb,eb⟩ := fa.exists_subset_finite_image_eq sa
  refine ⟨fb.toFinset, ?_⟩
  unfold Pin
  rw [fb.coe_toFinset,eb,hA]
  exact ⟨fun _ h => (closure_le U).mpr sb h, fun g h => ⟨g,h,rfl⟩⟩

variable {π : G →* P} {R : Finset G}

theorem pin_lift {u : P} (h : u ∈ Subgroup.closure (π '' (R : Set G))) :
    ∃ b : G, π b = u ∧ ∀ x : X, Pin π R x → b • x = x := by
  rw [← MonoidHom.map_closure] at h
  obtain ⟨b,hb,e⟩ := h
  exact ⟨b,e,fun _ hx => hx.1 _ hb⟩

theorem pin_conj (g : G) (hx : Pin π R x) (hy : Pin π R (g • x))
    {u : P} (h : u ∈ Subgroup.closure (π '' (R : Set G))) :
    π g * u * (π g)⁻¹ ∈ Subgroup.closure (π '' (R : Set G)) := by
  obtain ⟨b,rfl,fix⟩ := pin_lift (X := X) h
  rw [← map_inv,← map_mul,← map_mul]
  apply hy.2
  rw [mul_smul,inv_smul_smul,mul_smul,fix x hx]

theorem pin_stay (g : G) (hx : Pin π R x) (hy : Pin π R (g • x)) :
    π g ∈ normalizer (Subgroup.closure (π '' (R : Set G)) : Set P) := by
  refine mem_normalizer_iff.mpr fun u => ⟨pin_conj g hx hy, fun h => ?_⟩
  have n := pin_conj g⁻¹ hy (by rw [inv_smul_smul]; exact hx) h
  rwa [map_inv,inv_inv,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,mul_assoc,
    inv_mul_cancel,mul_one] at n

universe v

theorem with_pin_chart {P' : Type v} [Group P'] [Group.IsNilpotent P'] [Group.FG P']
    [Countable P'] {π' : G →* P'} (surj : Function.Surjective π') (ker : K = π'.ker)
    (R : Finset G) {Z : Prop}
    (all : ∀ (Q : Type v) [Group Q] [Group.IsNilpotent Q] [Group.FG Q] [Countable Q],
      Chart K {x : X | Pin π' R x} Q → Z) : Z := by
  let J := Subgroup.closure (π' '' (R : Set G))
  let N := normalizer (J : Set P')
  let W := J.subgroupOf N
  have le : J ≤ N := le_normalizer
  have : W.Normal := (normal_subgroupOf_iff_le_normalizer le).mpr le_rfl
  have : Group.FG N := (Group.fg_iff_subgroup_fg N).mpr (nil_all_subgroups_fg _ _)
  let Q := N ⧸ W
  have : Group.FG Q := Group.fg_of_surjective (f := QuotientGroup.mk' W)
    (QuotientGroup.mk_surjective : Function.Surjective (QuotientGroup.mk : N → Q))
  have : Countable Q := (QuotientGroup.mk_surjective : Function.Surjective
      (QuotientGroup.mk : N → Q)).countable
  let L := N.comap π'
  let δ (g : G) : Q := if h : π' g ∈ N then QuotientGroup.mk (⟨π' g,h⟩ : N) else 1
  have d1 : ∀ g ∈ L, δ g = 1 ↔ π' g ∈ J := by
    intro g hg
    have m : π' g ∈ N := hg
    simp only [δ,dite_eq_left m]
    exact QuotientGroup.eq_one_iff (N := W) (⟨π' g,m⟩ : N)
  have sur : ∀ q : Q, ∃ g ∈ L, δ g = q := by
    intro q
    obtain ⟨u,rfl⟩ := (QuotientGroup.mk_surjective : Function.Surjective
      (QuotientGroup.mk : N → Q)) q
    obtain ⟨g,e⟩ := surj (u : P')
    have m : π' g ∈ N := e.symm ▸ u.property
    refine ⟨g,m,?_⟩
    simp only [δ,dite_eq_left m]
    exact congrArg (QuotientGroup.mk : N → Q) (Subtype.ext e)
  choose rep repL repQ using sur
  have h1 := (d1 1 L.one_mem).mpr (by rw [map_one]; exact J.one_mem)
  apply all Q
  refine ⟨L,δ,h1,?_,?_,fun x hx g hy => pin_stay g hx hy,?_,?_,
    fun q => if q = 1 then 1 else rep q,ite_eq_left rfl,?_⟩
  · intro a ha b hb
    have ma : π' a ∈ N := ha
    have mb : π' b ∈ N := hb
    have m : π' (a*b) ∈ N := L.mul_mem ha hb
    simp only [δ,dite_eq_left ma,dite_eq_left mb,dite_eq_left m]
    exact congrArg (QuotientGroup.mk : N → Q)
      (show (⟨π' (a*b),m⟩ : N) = ⟨π' a,ma⟩ * ⟨π' b,mb⟩ from Subtype.ext (map_mul π' _ _))
  · intro k hk
    have m : π' k ∈ J := by rw [show π' k = 1 from (show k ∈ π'.ker by rwa [← ker])]; exact J.one_mem
    exact ⟨le m,(d1 k (le m)).mpr m⟩
  · intro x hx g hg
    have m := hx.2 g hg
    exact (d1 _ (le m)).mpr m
  · intro g hg eg
    obtain ⟨b,e,fix⟩ := pin_lift (X := X) ((d1 g hg).mp eg)
    refine ⟨g*b⁻¹,?_,?_⟩
    · rw [ker]
      change π' (g*b⁻¹) = 1
      rw [map_mul,map_inv,e,mul_inv_cancel]
    intro x hx
    rw [mul_smul,inv_smul_eq_iff.mpr (fix x hx).symm]
  · intro q
    by_cases eq : q = 1
    · rw [ite_eq_left eq,eq]; exact ⟨L.one_mem,h1⟩
    rw [ite_eq_right eq]
    exact ⟨repL q,repQ q⟩

end Weiss
end
end

/-! ## Proj -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {K H : Subgroup G} {F E U' V : Set G} {q m n : ℕ}

variable {Q : Type*} [Group Q] {P R : Set Q} {g a : G}

def Proj (c : Chart K Y Q) (P : Set Q) (x y : X) :=
  ∃ g ∈ c.L, c.δ g ∈ P ∧ g • x = y

variable {c : Chart K Y Q}

theorem Chart.inv (c : Chart K Y Q) (h : g ∈ c.L) : c.δ g⁻¹ = (c.δ g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← c.mul g⁻¹ (c.L.inv_mem h) _ h,inv_mul_cancel,c.one])

theorem Chart.unique (c : Chart K Y Q) (hx : x ∈ Y) (ha : a ∈ c.L) (hg : g ∈ c.L)
    (e : a • x = g • x) : c.δ a = c.δ g := by
  have h := c.stab x hx (g⁻¹*a) (by rw [mul_smul,e,inv_smul_smul])
  rw [c.mul _ (c.L.inv_mem hg) _ ha,c.inv hg] at h
  exact (inv_mul_eq_one.mp h).symm

theorem Proj.comp (h : Proj c R y z) (k : Proj c P x y) : Proj c (R*P) x z := by
  obtain ⟨a,u,v,rfl⟩ := k
  obtain ⟨b,r,s,rfl⟩ := h
  exact ⟨b*a,c.L.mul_mem r u,mem_mul.mpr ⟨b |> c.δ,s,c.δ a,v,(c.mul b r a u).symm⟩,
    mul_smul _ _ _⟩

theorem Proj.symm (h : Proj c P x y) (t : Test P) : Proj c P y x := by
  obtain ⟨a,u,v,rfl⟩ := h
  exact ⟨a⁻¹,c.L.inv_mem u,by rw [c.inv u]; exact t.inv v,inv_smul_smul _ _⟩

theorem Proj.mono (h : Proj c P x y) (sub : P ⊆ R) : Proj c R x y :=
  let ⟨a,u,v,e⟩ := h; ⟨a,u,sub v,e⟩

theorem Chart.proj_k (c : Chart K Y Q) (h : Step (K : Set G) x y) :
    Proj c 1 x y := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g,(c.ker _ hg).1,mem_one.mpr (c.ker _ hg).2,e⟩

theorem Proj.k (h : Proj c 1 x y) (hx : x ∈ Y) : Step (K : Set G) x y := by
  obtain ⟨g,hg,q,e⟩ := h
  obtain ⟨k,hk,m⟩ := c.pinch _ hg (mem_one.mp q)
  exact ⟨k,hk,(m _ hx).symm.trans e⟩

theorem Proj.ident (h : Proj c P x y) (hx : x ∈ Y) (hg : g ∈ c.L)
    (e : g • x = y) : c.δ g ∈ P := by
  obtain ⟨a,ha,va,ea⟩ := h
  rwa [c.unique hx hg ha (e.trans ea.symm)]

def Chart.image (c : Chart K Y Q) (S : Set G) : Set Q := c.δ '' (S ∩ (c.L : Set G))

theorem Chart.proj (c : Chart K Y Q) (hx : x ∈ Y) (hy : y ∈ Y) (h : Step S x y) :
    Proj c (c.image S) x y := by
  obtain ⟨g,hg,rfl⟩ := h
  have m := c.stay x hx g hy
  exact ⟨g,m,⟨g,⟨hg,m⟩,rfl⟩,rfl⟩

theorem Chart.control [K.Normal] (c : Chart K Y Q) (h : Envelope K S) :
    (c.image S).Finite ∧ ∃ F : Set G, Test F ∧ F ⊆ (K : Set G) ∧
      ∀ g ∈ S, g ∈ c.L → ∃ k ∈ Subgroup.closure F,
        ∀ x ∈ Y, g • x = c.rep (c.δ g) • (k • x) := by
  obtain ⟨L,U,hl,hu,sk,v⟩ := h
  have repr : ∀ g : G, ∃ k ∈ K, g ∈ c.L →
      ∀ x ∈ Y, g • x = c.rep (c.δ g) • (k • x) := by
    intro g
    by_cases m : g ∈ c.L
    · have r := c.sect (c.δ g)
      obtain ⟨k,hk,ok⟩ := c.pinch ((c.rep (c.δ g))⁻¹*g) (c.L.mul_mem (c.L.inv_mem r.1) m)
        (by rw [c.mul _ (c.L.inv_mem r.1) _ m,c.inv r.1,r.2,inv_mul_cancel])
      refine ⟨k,hk,fun _ x hx => ?_⟩
      rw [← ok x hx,mul_smul,smul_inv_smul]
    exact ⟨1,K.one_mem,fun hx => (m hx).elim⟩
  choose k hk rep using repr
  let s (a : G) := (c.rep (c.δ a))⁻¹ * a
  let B := (fun p : G × G => MulAut.conj (s p.1) p.2) '' (L ×ˢ U)
  let F := closeTest ((k '' L) ∪ B)
  have ff : Test F := toTest ((hl.image k).union ((hl.prod hu.fin).image _))
  have fk : F ⊆ (K : Set G) := by
    apply close_sub
    refine union_subset (by rintro _ ⟨p,_,rfl⟩; exact hk p) ?_
    rintro _ ⟨⟨a,b⟩,⟨_,hb⟩,rfl⟩
    exact sub_twist sk (show s a ∈ Subgroup.normalizer (K : Set G)
      by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _) ⟨b,hb,rfl⟩
  have dec : ∀ g ∈ S, g ∈ c.L →
      ∃ a ∈ L, a ∈ c.L ∧ c.δ a = c.δ g ∧
      ∃ b ∈ Subgroup.closure U, a*b=g := by
    intro g hg m
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp (v hg)
    have r := c.ker b ((Subgroup.closure_le K).mpr sk hb)
    have ma : a ∈ c.L := by simpa using c.L.mul_mem m (c.L.inv_mem r.1)
    exact ⟨a,ha,ma,by rw [c.mul _ ma _ r.1,r.2,mul_one],b,hb,rfl⟩
  refine ⟨(hl.image c.δ).subset ?_,F,ff,fk,?_⟩
  · rintro q ⟨g,⟨hg,mg⟩,rfl⟩
    obtain ⟨a,ha,_,e,_⟩ := dec g hg mg
    exact ⟨a,ha,e⟩
  intro g hg mg
  obtain ⟨a,ha,ma,e,b,hb,rfl⟩ := dec g hg mg
  refine ⟨MulAut.conj (s a) b * k a,?_,?_⟩
  · have sub : twist (s a) U ⊆ F := by
      rintro _ ⟨w,hw,rfl⟩
      exact subset_close (.inr ⟨(a,w),⟨ha,hw⟩,rfl⟩)
    have t : k a ∈ Subgroup.closure F := Subgroup.subset_closure (subset_close (.inl ⟨a,ha,rfl⟩))
    exact (Subgroup.closure F).mul_mem (Subgroup.closure_mono sub
      (twist_closure (F := U) Subset.rfl (s a) ⟨b,hb,rfl⟩)) t
  intro x hx
  have d : k a • x = s a • x := by
    rw [show s a = (c.rep (c.δ a))⁻¹ * a from rfl, mul_smul,rep a ma x hx,inv_smul_smul]
  rw [← e,mul_smul (MulAut.conj _ _) _ _,d,← mul_smul,← mul_smul]
  congr 1
  rw [MulAut.conj_apply]
  unfold s
  group

theorem Chart.planned [K.Normal] (c : Chart K Y Q) (h : BoundedBy K S) :
    ∃ F : Set G, Test F ∧ F ⊆ (K : Set G) ∧
      ∀ E : Set G, E.Finite → E ⊆ S →
        ∃ M : Set G, Test M ∧ M ⊆ (Subgroup.closure F : Set G) ∧
          ∀ x ∈ Y, ∀ y ∈ Y, Step E x y →
            ∀ p : Q, Proj c {p} x y → Step M x ((c.rep p)⁻¹ • y) := by
  obtain ⟨_,F,hf,fk,ok⟩ := c.control h.1
  refine ⟨F,hf,fk,?_⟩
  intro E he sub
  have aux : ∀ g : G, ∃ k ∈ Subgroup.closure F,
      g ∈ E → g ∈ c.L → ∀ x ∈ Y, g • x = c.rep (c.δ g) • (k • x) := by
    intro g
    by_cases m : g ∈ E ∧ g ∈ c.L
    · obtain ⟨k,hk,v⟩ := ok g (sub m.1) m.2
      exact ⟨k,hk,fun _ _ => v⟩
    exact ⟨1,Subgroup.one_mem _,fun a b => (m ⟨a,b⟩).elim⟩
  choose k hk w using aux
  refine ⟨closeTest (k '' E),toTest (he.image k),close_sub (by rintro _ ⟨g,_,rfl⟩; exact hk g),?_⟩
  rintro x hx _ hy ⟨g,hg,rfl⟩ p u
  have m := c.stay x hx g hy
  have e : c.δ g = p := u.ident hx m rfl
  exact ⟨k g,subset_close ⟨g,hg,rfl⟩,by rw [w _ hg m x hx,e,inv_smul_smul]⟩

end Weiss
end
end
