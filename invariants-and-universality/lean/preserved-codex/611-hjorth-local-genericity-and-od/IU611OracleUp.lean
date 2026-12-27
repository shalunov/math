import IU611OracleDown

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

open IU823FO
variable (J : Inclusion N M)


variable {o f : Program N} {O F : Program M} {W : N.obj}

def rowFn (M : Sets.{u}) [ZF M] (A : M.obj) (i : Numbers M) : Program M :=
  IU823FO.val (machine M) (IU823FO.read (machine M) A i.v)

theorem rowUp (A : N.obj) (i : Numbers N) :
    (direct J).Rel (rowFn N A i) (rowFn M (J.up A) (liftN J i)) := by
  intro j
  unfold rowFn
  change liftN J _ = IU823FO.val (machine M) (IU823FO.read (machine M) (J.up A) (J.up i.v)) (liftN J j)
  rw [←readUp J A i.v]
  exact valUp J _ _

theorem runInduction (ho : Inside O) (A : M.obj) (n : Numbers M)
    (step : ∀ i, i < n → (∀ j, j < i → Computes O (rowFn M A j)) →
      Computes O (rowFn M A i)) : ∀ i, i < n → Computes O (rowFn M A i) := by
  suffices ∀ k : Numbers M, ∀ i, i < k → i < n → Computes O (rowFn M A i) from
    fun i h => this n i h h
  intro k
  apply IU823FO.D.ind (r:=fun k => ∀ i, i < k → i < n → Computes O (rowFn M A i))
    _ (fun i h => (lt0 i h).elim) _ k
  · unfold rowFn
    apply IU823FO.D.allN
    apply IU823FO.D.imp; · fg
    apply IU823FO.D.imp; · fg
    apply IU823FO.D.comp (FnV.fixed ho)
    apply FnV.rd
    exact (V.const (M:=machine M) A).rd (IU823FO.Num.norm (V.last _)).v
  intro i ih j h hj
  rcases ltS.mp h with rfl|l
  · exact step _ hj (fun u hu => ih u hu (IU823FO.trans hu hj))
  exact ih j l hj

theorem computesUp (ho : Inside o) (hO : Inside O) (p : (direct J).Rel o O)
    (h : Computes o f) (rel : (direct J).Rel f F) : Computes O F := by
  obtain ⟨A,n,W,r,w,x,hx,g⟩ := (finite_execution ho).mp h
  have rows : ∀ i, i < liftN J n → Computes O (rowFn M (J.up A) i) := by
    apply runInduction hO
    intro i hi ih
    obtain ⟨i,rfl⟩ := liftSurj J i
    obtain ⟨_,T,t,op⟩ := r i ((liftLt J).mp hi)
    apply Bridge.simulate p (rowUp J A i) hO _ op
    rintro l ⟨_,e,k⟩
    obtain ⟨j,hj,rfl⟩ := (t _).mp e
    have eq : rowFn N A j = l := k.fun_eq
    exact ⟨_,eq ▸ rowUp J A j,ih _ ((liftLt J).mpr hj)⟩
  obtain ⟨j,hj,rfl⟩ := (w _).mp hx
  have eq : rowFn N A j = f := g.fun_eq
  have v : (direct J).Rel f (rowFn M (J.up A) (liftN J j)) := eq ▸ rowUp J A j
  rw [rel.unique v]
  exact rows _ ((liftLt J).mpr hj)

theorem turingUp {a b : Tape N} (h : TLe a b) : TLe (liftTape J a) (liftTape J b) :=
  computesUp J (bitIn b) (bitIn _) (bitUp J b) h (bitUp J a)

theorem turingDown {a b : Tape N} (h : TLe (liftTape J a) (liftTape J b)) : TLe a b := by
  obtain ⟨x,e,k⟩ := lowerInside J h
  have eq : x = a := Real.ext (J.injective (congrArg Real.v e))
  exact eq ▸ k

theorem degreeUp (a : Tape N) : J.up (degree a) = degree (liftTape J a) := by
  apply z.ext
  intro i
  refine (J.members ..).trans (Iff.trans ?_ (degree_spec (liftTape J a) i).symm)
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨_,rfl,p,q⟩ := (degree_spec a _).mp h
    exact ⟨_,rfl,turingUp J p,turingUp J q⟩
  rintro ⟨r,rfl,p,q⟩
  obtain ⟨b,rfl,h⟩ := lowerInside J q
  exact ⟨_,(degree_spec a _).mpr ⟨b,rfl,turingDown J p,h⟩,rfl⟩

end IU611.Hjorth
