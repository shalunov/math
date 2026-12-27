module

public import LocalExtension

/-!
A free shift with separate coordinates for each displacement.
A disjoint four-letter alphabet is reserved for extending partially
specified legal arrays. Only finitely many coordinates are read.
-/

@[expose] public section
noncomputable section
namespace Weiss.Window

open Classical Set
open scoped Pointwise

variable {G : Type*} [Group G] (C : G → Type)

structure Model where
  val : Tape (fun h => C h ⊕ Fin 4)
  good : ∀ h, h ≠ 1 → ∀ r, val h r ≠ val h (h*r)

namespace Model

variable {C}

theorem ext {x y : Model C} (e : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : MulAction G (Model C) where
  smul g x := ⟨shift g x.val,fun h nh r => by
    unfold shift
    rw [mul_assoc]
    exact x.good h nh _⟩
  one_smul x := ext (by funext h r; exact congrArg (x.val h) (mul_one r))
  mul_smul g h x := ext (by funext t r; exact congrArg (x.val t) (mul_assoc r g h).symm)

theorem moved (x : Model C) (g h r : G) : (g • x).val h r = x.val h (r*g) := rfl

instance : IsCancelSMul G (Model C) := by
  refine IsCancelSMul.mk ?_
  intro a b x e
  by_contra h
  have ne : b*a⁻¹ ≠ 1 := fun eq => h (mul_inv_eq_one.mp eq).symm
  have k := congrArg (fun y : Model C => y.val (b*a⁻¹) 1) e
  apply x.good _ ne a
  simpa only [moved,one_mul,inv_mul_cancel_right] using k

def determined (A : Set (Model C)) :=
  ∃ I F : Set G, I.Finite ∧ F.Finite ∧ 1 ∉ I ∧
    ∀ x y : Model C, (∀ h ∈ I, ∀ r ∈ F, x.val h r = y.val h r) → (x ∈ A ↔ y ∈ A)

def alg (C : G → Type) [∀ h, Finite (C h)] : Locality G (Model C) where
  good := determined
  full := ⟨∅,∅,finite_empty,finite_empty,notMem_empty _,fun _ _ _ => Iff.rfl⟩
  neg := by
    rintro A ⟨I,F,i,f,t,m⟩
    exact ⟨I,F,i,f,t,fun x y e => not_congr (m x y e)⟩
  both := by
    rintro A B ⟨I,F,i,f,t,m⟩ ⟨J,H,j,h,u,n⟩
    refine ⟨I ∪ J,F ∪ H,i.union j,f.union h,fun e => e.elim t u,?_⟩
    intro x y e
    exact and_congr (m _ _ fun _ a _ b => e _ (.inl a) _ (.inl b))
      (n _ _ fun _ a _ b => e _ (.inr a) _ (.inr b))
  move := by
    rintro g A ⟨I,F,i,f,t,m⟩
    refine ⟨I,(fun r => r*g) '' F,i,f.image _,t,?_⟩
    intro x y e
    exact m (g • x) (g • y) (fun _ a _ b => e _ a _ (mem_image_of_mem _ b))
  pieces := by
    intro S hs
    let I := S \ {1}
    have fi : I.Finite := hs.sdiff
    have ni : (1 : G) ∉ I := fun h => h.2 rfl
    let : Finite I := fi.to_subtype
    let D := (h : I) → C h.val ⊕ Fin 4
    let f (x : Model C) : D := fun h => x.val h.val 1
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin D
    refine ⟨n,fun x => e (f x),?_,?_⟩
    · intro j
      refine ⟨I,{1},fi,finite_singleton _,ni,?_⟩
      intro x y a
      have eq : f x = f y := funext fun h => a _ h.property 1 rfl
      simp only [mem_ofPred_eq,eq]
    rintro x _ ⟨⟨g,hg,rfl⟩,ne⟩ eq
    have ng : g ≠ 1 := by rintro rfl; exact ne (one_smul _ _).symm
    let h : I := ⟨g,hg,ng⟩
    have w := congrFun (e.injective eq) h
    apply x.good g ng 1
    change x.val g 1 = x.val g (1*g) at w
    simpa only [one_mul,mul_one] using w

theorem fallback [Countable G] (h : G) :
    ∃ f : G → Fin 4, h ≠ 1 → ∀ r, f r ≠ f (h*r) := by
  let : MeasurableSpace G := ⊤
  let : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  have ha : BorelAction G G := fun _ => measurable_of_countable _
  have hs := singleMove_test h
  have bd (x : G) (_ : x ∈ (univ : Set G)) :
      {y | y ∈ univ ∧ Adj (singleMove h) x y}.ncard ≤ 3 :=
    (((Locality.ball_bound hs.fin x).sub (B := {y | y ∈ univ ∧ Adj (singleMove h) x y})
      (fun _ e => ⟨x,rfl,e.2.1⟩)).2.trans (singleMove_count h))
  obtain ⟨f,_,sep⟩ := (ha.adj hs).color MeasurableSet.univ bd
  refine ⟨f,fun nh r => sep r (mem_univ _) (h*r) (mem_univ _) ?_⟩
  exact ⟨⟨h,.inl rfl,rfl⟩,fun eq => nh (mul_right_cancel (eq.symm.trans (one_mul r).symm))⟩

/-- Extend even a non-maximal finite window. Constraints across its
boundary hold automatically because the two alphabets are disjoint. -/
theorem extend [Countable G] {I V : Set G} {w : Tape C} (p : Legal I V w) :
    ∃ x : Model C, ∀ h ∈ I, ∀ r ∈ V, x.val h r = .inl (w h r) := by
  choose f hf using (fallback (G := G))
  let a (h r : G) : C h ⊕ Fin 4 :=
    if h ∈ I ∧ r ∈ V then .inl (w h r) else .inr (f h r)
  have ok (h) (nh : h ≠ 1) (r) : a h r ≠ a h (h*r) := by
    unfold a
    split <;> split
    · rename_i p1 p2
      exact fun e => p _ p1.1 _ p1.2 p2.2 (Sum.inl.inj e)
    · simp
    · simp
    exact fun e => hf _ nh _ (Sum.inr.inj e)
  exact ⟨⟨a,ok⟩,fun _ hh _ hr => ite_eq_left ⟨hh,hr⟩⟩

end Model
namespace Model

variable {C} {k : ℕ} {U : Set G}

theorem localColor [∀ h, Finite (C h)] (cover : (alg C).Cover U k) :
    ∃ (d : ℕ) (I F : Set G) (f : Model C → Fin k),
      I.Finite ∧ (1 : G) ∉ I ∧ F.Finite ∧ 1 ∈ F ∧
      (∀ x y : Model C, (∀ h ∈ I, ∀ r ∈ F, x.val h r = y.val h r) → f x = f y) ∧
      ∀ i, Small U {x | f x = i} d := by
  obtain ⟨d,A,good,cov⟩ := cover
  obtain ⟨f,mf,mem⟩ := (alg C).chooseCover (fun i => (good i).1) cov
  have loc (i : Fin k) : determined {x | f x = i} := mf i
  choose I F hi hf ni same using loc
  refine ⟨d,⋃ i, I i,insert 1 (⋃ i, F i),f,finite_iUnion hi,?_,
    (finite_iUnion hf).insert _,mem_insert _ _,?_,?_⟩
  · intro h
    obtain ⟨i,e⟩ := mem_iUnion.mp h
    exact ni i e
  · intro x y e
    exact (same (f y) x y (fun h hh r hr =>
      e h (mem_iUnion.mpr ⟨_,hh⟩) r (.inr (mem_iUnion.mpr ⟨_,hr⟩)))).mpr rfl
  intro i
  exact (good i).2.sub Subset.rfl (fun x h => (show f x = i from h) ▸ mem x)

theorem table [Countable G] {I F : Set G} {f : Model C → Fin k}
    (same : ∀ x y : Model C, (∀ h ∈ I, ∀ r ∈ F, x.val h r = y.val h r) → f x = f y) :
    ∃ read : Tape C → Fin k,
      (∀ w v, (∀ h ∈ I, ∀ r ∈ F, w h r = v h r) → read w = read v) ∧
      (∀ w x, (∀ h ∈ I, ∀ r ∈ F, x.val h r = .inl (w h r)) → read w = f x) := by
  choose b hb using (fallback (G := G))
  let x₀ : Model C := ⟨fun h r => .inr (b h r),fun h nh r e => hb h nh r (Sum.inr.inj e)⟩
  let fits (w : Tape C) (x : Model C) := ∀ h ∈ I, ∀ r ∈ F, x.val h r = .inl (w h r)
  let read (w : Tape C) := if e : ∃ x, fits w x then f e.choose else f x₀
  have eval (w) (x) (m : fits w x) : read w = f x := by
    have e : ∃ x, fits w x := ⟨x,m⟩
    unfold read
    rw [dite_eq_left e]
    exact same _ _ (fun h hh r hr => (e.choose_spec h hh r hr).trans (m h hh r hr).symm)
  refine ⟨read,?_,eval⟩
  intro w v e
  have eq : fits w = fits v := by
    funext x
    apply propext
    exact ⟨fun a h hh r hr => (a h hh r hr).trans (congrArg Sum.inl (e h hh r hr)),
      fun a h hh r hr => (a h hh r hr).trans (congrArg Sum.inl (e h hh r hr).symm)⟩
  unfold read
  rw [eq]

/-- The free model bounds paths on every legal finite input. The
one-step enlargement is used before knowing the new vertex is in D. -/
theorem extract [Countable G] [∀ h, Finite (C h)] (hu : Test U)
    (cover : (alg C).Cover U k) : Nonempty (Rule U C k) := by
  obtain ⟨d,I,F,f,hi,ni,hf,one,same,bound⟩ := localColor cover
  obtain ⟨read,depends,eval⟩ := table same
  let D := U^d
  have hd := hu.pow d
  refine ⟨⟨I,F,D,hi,ni,hf,one,hd.fin,hd.one,read,depends,?_⟩⟩
  intro w legal i p path
  obtain ⟨x,agree⟩ := extend legal
  have start : (1 : G) ∈ U * D := by simpa using mul_mem_mul hu.one hd.one
  have readAt (r : G) (hr : r ∈ U * D) : read (shift r w) = f (r • x) := by
    apply eval
    intro h hh t ht
    have a : t*r ∈ guard U D F := by
      have inv : (1 : G) ∈ (U*D)⁻¹ := mem_inv.mpr (by simpa)
      simpa only [mul_one,guard] using mul_mem_mul (mul_mem_mul ht hr) inv
    exact agree _ hh _ a
  let Y := {z | f z = i}
  have inside (r : G) (s : Reach U Y x (r • x)) : r ∈ D := by
    obtain ⟨a,ha,e⟩ := (bound i).step hu s
    exact IsCancelSMul.right_cancel a r x e ▸ ha
  apply inside
  induction path with
  | refl color =>
    have m : f ((1 : G) • x) = i := (readAt 1 start).symm.trans color
    rw [one_smul] at m ⊢
    exact .refl m
  | @tail r s _ edge color ih =>
    obtain ⟨u,hu',rfl⟩ := edge
    have h : u*r ∈ U * D := mul_mem_mul hu' (inside r ih)
    exact ih.tail ⟨u,hu',(mul_smul u r x).symm⟩ ((readAt _ h).symm.trans color)

end Model

end Weiss.Window
end
end
