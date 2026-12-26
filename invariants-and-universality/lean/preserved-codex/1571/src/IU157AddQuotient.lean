module
public import IU156Boundary
public import IU157Glue
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! The three-coordinate quotient for the additive languages of Theorem 15.7.1.
Use the two-sided annihilator for either the product or the bracket. -/

@[expose] public section
universe u v w
namespace IU.Root.Ch17.JointGroups.Boundary.Olive
namespace AddGlue
noncomputable section

variable {R : Type v} [CommRing R] {A : Type u} [AddCommGroup A] [Module R A]
    (F : A →ₗ[R] A →ₗ[R] A)

def ann : Submodule R A := F.ker ⊓ F.flip.ker

theorem mem_ann {x : A} : x ∈ ann F ↔ ∀ y, F x y = 0 ∧ F y x = 0 := by
  constructor
  · rintro ⟨h, k⟩ y
    exact ⟨LinearMap.congr_fun (LinearMap.mem_ker.mp h) y,
      LinearMap.congr_fun (LinearMap.mem_ker.mp k) y⟩
  · intro h
    exact ⟨LinearMap.mem_ker.mpr (LinearMap.ext fun y => (h y).1),
      LinearMap.mem_ker.mpr (LinearMap.ext fun y => (h y).2)⟩

def kernel : Submodule R (A × A × A) where
  carrier := {x | x.1 ∈ ann F ∧ x.2.1 ∈ ann F ∧ x.1 + x.2.1 = x.2.2}
  zero_mem' := ⟨(ann F).zero_mem, (ann F).zero_mem, zero_add _⟩
  add_mem' := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ ⟨ha,hb,hc⟩ ⟨hd,he,hf⟩
    change a + b = c at hc
    change d + e = f at hf
    subst c f
    exact ⟨(ann F).add_mem ha hd, (ann F).add_mem hb he, add_add_add_comm a d b e⟩
  smul_mem' := by
    rintro r ⟨a,b,c⟩ ⟨ha,hb,hc⟩
    change a + b = c at hc
    subst c
    exact ⟨(ann F).smul_mem r ha, (ann F).smul_mem r hb, (smul_add r a b).symm⟩

abbrev Q := (A × A × A) ⧸ kernel F

def mk : (A × A × A) →ₗ[R] Q F := (kernel F).mkQ

theorem mk_surjective : Function.Surjective (mk F) := (kernel F).mkQ_surjective

theorem mk_zero_iff (a b c : A) :
    mk F (a,b,c) = 0 ↔ a ∈ ann F ∧ b ∈ ann F ∧ a + b = c :=
  Submodule.Quotient.mk_eq_zero (kernel F)

theorem mk_eq_iff (a b c d e f : A) :
    mk F (a,b,c) = mk F (d,e,f) ↔
      a - d ∈ ann F ∧ b - e ∈ ann F ∧ (a - d) + (b - e) = c - f :=
  Submodule.Quotient.eq (kernel F)

def coord : (A × A × A) →ₗ[R] (A × A × A) →ₗ[R] (A × A × A) :=
  LinearMap.mk₂ R (fun x y : A × A × A => (F x.1 y.1, F x.2.1 y.2.1, F x.2.2 y.2.2))
    (by intros; simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, Prod.mk_add_mk])
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, Prod.smul_mk])
    (by intros; simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk])
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk])

private theorem killed {x : A × A × A} (hx : x ∈ kernel F) (y : A × A × A) :
    coord F x y = 0 ∧ coord F y x = 0 := by
  have ha := (mem_ann F).mp hx.1 y.1
  have hb := (mem_ann F).mp hx.2.1 y.2.1
  have hc := (mem_ann F).mp (hx.2.2 ▸ (ann F).add_mem hx.1 hx.2.1 : x.2.2 ∈ ann F) y.2.2
  exact ⟨Prod.ext ha.1 (Prod.ext hb.1 hc.1), Prod.ext ha.2 (Prod.ext hb.2 hc.2)⟩

/-- Descend the coordinatewise operation in both arguments. -/
def op : Q F →ₗ[R] Q F →ₗ[R] Q F :=
  let g := (coord F).compr₂ (mk F)
  have h : kernel F ≤ g.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    exact (congrArg (mk F) (killed F hx y).1).trans (map_zero _)
  have k : kernel F ≤ g.flip.ker := by
    intro y hy
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    exact (congrArg (mk F) (killed F hy x).2).trans (map_zero _)
  g.liftQ₂ (kernel F) (kernel F) h k

theorem op_mk (x y : A × A × A) :
    op F (mk F x) (mk F y) = mk F (F x.1 y.1, F x.2.1 y.2.1, F x.2.2 y.2.2) := rfl

/-- Lift a tuple to the cube, project its evaluations onto the three factors, then
apply the quotient map. This includes the empty scalar alphabet of plain rings. -/
theorem models {K : Type w} {E : Set (AdditiveWord K × AdditiveWord K)}
    (r : K → R) (h : AdditiveModels E (fun x y => F x y) (fun k x => r k • x)) :
    AdditiveModels E (fun x y => op F x y) (fun k x => r k • x) := by
  intro e he v
  choose x hx using fun i => mk_surjective F (v i)
  have hv : v = mk F ∘ x := (funext hx).symm
  let f := fun a b => coord F a b
  let s := fun k (a : A × A × A) => r k • a
  have hmap := AdditiveWord.eval_map (f := f) (s := s)
    (g := fun a b => op F a b) (t := fun k a => r k • a)
    (mk F) (map_zero _) (map_neg _) (map_add _) (fun _ _ => rfl)
    (fun k a => map_smul (mk F) (r k) a) x
  rw [hv, ← hmap, ← hmap]
  apply congrArg
  have hp (m : (A × A × A) →ₗ[R] A) (hm : ∀ a b, m (f a b) = F (m a) (m b)) :
      m (e.1.eval f s x) = m (e.2.eval f s x) := by
    have hproj := AdditiveWord.eval_map (f := f) (s := s)
      (g := fun a b => F a b) (t := fun k a => r k • a)
      m (map_zero _) (map_neg _) (map_add _) hm (fun k a => map_smul m (r k) a) x
    rw [hproj, hproj]
    exact h e he _
  exact Prod.ext (hp (LinearMap.fst _ _ _) (fun _ _ => rfl)) (Prod.ext
    (hp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)) (fun _ _ => rfl))
    (hp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)) (fun _ _ => rfl)))

theorem op_left (hl : ∀ x y z, F (F x y) z = 0) (x y z : Q F) :
    op F (op F x y) z = 0 := by
  obtain ⟨x,rfl⟩ := mk_surjective F x
  obtain ⟨y,rfl⟩ := mk_surjective F y
  obtain ⟨z,rfl⟩ := mk_surjective F z
  simp only [op_mk, hl]
  exact map_zero (mk F)

theorem op_right (hr : ∀ x y z, F x (F y z) = 0) (x y z : Q F) :
    op F x (op F y z) = 0 := by
  obtain ⟨x,rfl⟩ := mk_surjective F x
  obtain ⟨y,rfl⟩ := mk_surjective F y
  obtain ⟨z,rfl⟩ := mk_surjective F z
  simp only [op_mk, hr]
  exact map_zero (mk F)

theorem op_alt (ha : ∀ x, F x x = 0) (x : Q F) : op F x x = 0 := by
  obtain ⟨x,rfl⟩ := mk_surjective F x
  simp only [op_mk, ha]
  exact map_zero (mk F)

variable (hl : ∀ x y z, F (F x y) z = 0) (hr : ∀ x y z, F x (F y z) = 0)

@[instance_reducible] def ring : NonUnitalRing (Q F) where
  mul := fun x y => op F x y
  zero_mul y := show op F 0 y = 0 by rw [map_zero, LinearMap.zero_apply]
  mul_zero x := map_zero (op F x)
  left_distrib x y z := map_add (op F x) y z
  right_distrib x y z := show op F (x + y) z = op F x z + op F y z by
    rw [map_add, LinearMap.add_apply]
  mul_assoc x y z := (op_left F hl x y z).trans (op_right F hr x y z).symm

theorem tower : letI := ring F hl hr
    IsScalarTower R (Q F) (Q F) := by
  let := ring F hl hr
  exact ⟨fun k x y => show op F (k • x) y = k • op F x y by rw [map_smul, LinearMap.smul_apply]⟩

theorem commute : letI := ring F hl hr
    SMulCommClass R (Q F) (Q F) := by
  let := ring F hl hr
  exact ⟨fun k x y => (map_smul (op F x) k y).symm⟩

variable (ha : ∀ x, F x x = 0)

@[instance_reducible] def lieRing : LieRing (Q F) where
  bracket := fun x y => op F x y
  add_lie x y z := by rw [map_add, LinearMap.add_apply]
  lie_add x y z := map_add (op F x) y z
  lie_self := op_alt F ha
  leibniz_lie x y z := by rw [op_right F hr, op_left F hl, op_right F hr, add_zero]

@[instance_reducible] def lieAlgebra : letI := lieRing F hl hr ha
    LieAlgebra R (Q F) := by
  letI := lieRing F hl hr ha
  exact { (inferInstance : Module R (Q F)) with
    lie_smul := fun k x y => map_smul (op F x) k y }

/-- Equality of horizontal increments in the quotient by the annihilator. -/
def rel (x y z w : A) : Prop := (ann F).mkQ (x - y) = (ann F).mkQ (z - w)

theorem patch : Patch (rel F) (fun x y z => mk F (x,y,z)) where
  diag _ _ := rfl
  parallel x y := by simp [rel]
  cancel := by
    intro x y z w t a h k
    unfold rel at h k
    have ht := h.trans k.symm
    rw [map_sub, map_sub, sub_left_inj] at ht
    have hm : x - t ∈ ann F := (Submodule.Quotient.eq _).mp ht
    simp only [mk_eq_iff, hm, sub_self, Submodule.zero_mem, zero_add, add_zero, and_self]
  separate := by
    intro x t a b
    constructor <;> intro h
    · simpa [sub_eq_zero] using ((mk_eq_iff F _ _ _ _ _ _).mp h).2.2
    · simpa [sub_eq_zero] using ((mk_eq_iff F _ _ _ _ _ _).mp h).2.2

/-- The entire binary image vanishes in the annihilator quotient when triples vanish. -/
def data {K : Type w} (r : K → R) :
    AddPatch (fun x y => F x y) (fun k x => r k • x)
      (fun x y => op F x y) (fun k x => r k • x) where
  R := rel F
  q x y z := mk F (x,y,z)
  patch := patch F
  neg := by
    intro x y z w h
    unfold rel at h ⊢
    rw [neg_sub_neg, neg_sub_neg, ← neg_sub x y, ← neg_sub z w, map_neg, map_neg, h]
  add := by
    intro x y z w x' y' z' w' h k
    unfold rel at h k ⊢
    rw [add_sub_add_comm, add_sub_add_comm z, map_add, map_add, h, k]
  mul := by
    intro x y z w x' y' z' w' _ _
    have h (a b : A) : (ann F).mkQ (F a b) = 0 :=
      (Submodule.Quotient.mk_eq_zero (ann F)).mpr
        ((mem_ann F).mpr fun t => ⟨hl a b t, hr t a b⟩)
    simp only [rel, map_sub, h]
  smul := by
    intro k x y z w h
    unfold rel at h ⊢
    rw [← smul_sub, ← smul_sub (r k) z, map_smul, map_smul, h]
  map_zero := map_zero (mk F)
  map_neg x y z := map_neg (mk F) (x,y,z)
  map_add x y z x' y' z' := map_add (mk F) (x,y,z) (x',y',z')
  map_mul _ _ _ _ _ _ := rfl
  map_smul k x y z := map_smul (mk F) (r k) (x,y,z)

theorem prod_models {K : Type w} {E : Set (AdditiveWord K × AdditiveWord K)}
    {f : A → A → A} {s : K → A → A} (h : AdditiveModels E f s) :
    AdditiveModels E (fun x y : A × A => (f x.1 y.1, f x.2 y.2))
      (fun k x => (s k x.1, s k x.2)) := by
  intro e he v
  have hp (m : A × A →+ A)
      (hm : ∀ x y : A × A, m (f x.1 y.1, f x.2 y.2) = f (m x) (m y))
      (hs : ∀ k (x : A × A), m (s k x.1, s k x.2) = s k (m x)) :
      m (e.1.eval (fun x y : A × A => (f x.1 y.1, f x.2 y.2))
        (fun k x => (s k x.1, s k x.2)) v) =
      m (e.2.eval (fun x y : A × A => (f x.1 y.1, f x.2 y.2))
        (fun k x => (s k x.1, s k x.2)) v) := by
    have hproj := AdditiveWord.eval_map (f := fun x y : A × A => (f x.1 y.1, f x.2 y.2))
      (s := fun k x => (s k x.1, s k x.2)) (g := f) (t := s)
      m (map_zero _) (map_neg _) (map_add _) hm hs v
    rw [hproj, hproj]
    exact h e he _
  exact Prod.ext (hp (AddMonoidHom.fst _ _) (fun _ _ => rfl) (fun _ _ => rfl))
    (hp (AddMonoidHom.snd _ _) (fun _ _ => rfl) (fun _ _ => rfl))

end
end AddGlue

private theorem empty_op {B : Type u} (s : Empty → B → B) :
    s = Empty.elim := funext fun i => nomatch i

open AddGlue in
theorem ring_patch {E : Set (RingWord × RingWord)} {A : Type u} [NonUnitalRing A]
    (h : RingModels E A) (h3 : ∀ x y z : A, x * y * z = 0) :
    ∃ (B : Type u) (_ : NonUnitalRing B), RingModels E B ∧ RingModels E (B × B) ∧
      Nonempty (AddPatch ((· * ·) : A → A → A) (Empty.elim : Empty → A → A)
        ((· * ·) : B → B → B) Empty.elim) := by
  let F := LinearMap.mk₂ ℤ ((· * ·) : A → A → A) add_mul
    (fun k x y => map_zsmul (AddMonoidHom.mulRight y) k x) mul_add
    (fun k x y => map_zsmul (AddMonoidHom.mulLeft x) k y)
  have hr (x y z : A) : x * (y * z) = 0 := (mul_assoc x y z).symm.trans (h3 x y z)
  let := ring F h3 hr
  have hA : AdditiveModels E (fun x y => F x y) (fun (k : Empty) x => (Empty.elim k : ℤ) • x) := by
    rw [empty_op (fun (k : Empty) (x : A) => (Empty.elim k : ℤ) • x)]
    exact h
  have hb := models F Empty.elim hA
  have hB := empty_op (fun (k : Empty) (x : Q F) => (Empty.elim k : ℤ) • x)
  rw [hB] at hb
  have hc := prod_models hb
  rw [empty_op (fun (k : Empty) (x : Q F × Q F) => ((Empty.elim k : Q F → Q F) x.1, (Empty.elim k : Q F → Q F) x.2))] at hc
  have hp := data F h3 hr (Empty.elim : Empty → ℤ)
  rw [empty_op (fun (k : Empty) (x : A) => (Empty.elim k : ℤ) • x), hB] at hp
  exact ⟨Q F, inferInstance, hb, hc, ⟨hp⟩⟩

open AddGlue in
theorem algebra_patch {K : Type u} [Field K] {E : Set (AdditiveWord K × AdditiveWord K)}
    {A : Type u} [NonUnitalRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (h : AlgebraModels K E A) (h3 : ∀ x y z : A, x * y * z = 0) :
    ∃ (B : Type u) (_ : NonUnitalRing B) (_ : Module K B)
      (_ : IsScalarTower K B B) (_ : SMulCommClass K B B),
      AlgebraModels K E B ∧ AlgebraModels K E (B × B) ∧
      Nonempty (AddPatch ((· * ·) : A → A → A) ((· • ·) : K → A → A)
        ((· * ·) : B → B → B) ((· • ·) : K → B → B)) := by
  let F := LinearMap.mul K A
  have hr (x y z : A) : x * (y * z) = 0 := (mul_assoc x y z).symm.trans (h3 x y z)
  let := ring F h3 hr
  let := tower F h3 hr
  let := commute F h3 hr
  have hb := models F id (E := E) h
  exact ⟨Q F, inferInstance, inferInstance, inferInstance, inferInstance, hb,
    prod_models hb, ⟨data F h3 hr id⟩⟩

open AddGlue in
theorem lie_patch {K : Type u} [Field K] {E : Set (AdditiveWord K × AdditiveWord K)}
    {A : Type u} [LieRing A] [LieAlgebra K A] (h : LieModels E A)
    (h3 : ∀ x y z : A, ⁅⁅x,y⁆,z⁆ = 0) :
    ∃ (B : Type u) (_ : LieRing B) (_ : LieAlgebra K B),
      LieModels E B ∧ LieModels E (B × B) ∧
      Nonempty (AddPatch (fun x y : A => ⁅x,y⁆) ((· • ·) : K → A → A)
        (fun x y : B => ⁅x,y⁆) ((· • ·) : K → B → B)) := by
  let F := LinearMap.mk₂ K (fun x y : A => ⁅x,y⁆) add_lie smul_lie lie_add lie_smul
  have hr (x y z : A) : ⁅x,⁅y,z⁆⁆ = 0 := by rw [← lie_skew x _, h3, neg_zero]
  let := lieRing F h3 hr lie_self
  let := lieAlgebra F h3 hr lie_self
  have hb := models F id (E := E) h
  exact ⟨Q F, inferInstance, inferInstance, hb, prod_models hb, ⟨data F h3 hr id⟩⟩

/-- Forget all scalar symbols, using the empty alphabet in the carrier universe of
the first-order language. This also changes the original ring alphabet from Empty. -/
def AddPatch.noScalars {M B : Type u} [AddCommGroup M] [AddCommGroup B] {K : Type v}
    {f : M → M → M} {s : K → M → M} {g : B → B → B} {r : K → B → B}
    (p : AddPatch f s g r) : AddPatch f (PEmpty.elim : PEmpty.{u+1} → M → M) g PEmpty.elim where
  R := p.R
  q := p.q
  patch := p.patch
  neg := p.neg
  add := p.add
  mul := p.mul
  smul k := nomatch k
  map_zero := p.map_zero
  map_neg := p.map_neg
  map_add := p.map_add
  map_mul := p.map_mul
  map_smul k := nomatch k

#print axioms AddPatch.noScalars
#print axioms ring_patch
#print axioms algebra_patch
#print axioms lie_patch
end IU.Root.Ch17.JointGroups.Boundary.Olive
