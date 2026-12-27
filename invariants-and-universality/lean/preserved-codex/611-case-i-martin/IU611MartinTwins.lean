import IU611MartinLocalCode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {u : M.obj}

section
variable {N : Sets.{u}} [zn : ZF N] {J : Inclusion N M} {C R A : N.obj}

omit z zn in
theorem Restricts.equiv (k : Restricts J c r C R) (e : EquivalenceOn M c r) :
    EquivalenceOn N C R := by
  have lift (x) := (k.2.2.1 x).mp
  have eq := k.2.2.2
  refine ⟨k.2.1,fun _ m => (eq _ _ m m).mpr (e.2.1 _ (lift _ m)),?_,?_⟩
  · intro x y hx hy p
    exact (eq _ _ hy hx).mpr (e.2.2.1 _ _ (lift _ hx) (lift _ hy) ((eq _ _ hx hy).mp p))
  intro x y z hx hy hz p q
  exact (eq _ _ hx hz).mpr (e.2.2.2 _ _ _ (lift _ hx) (lift _ hy) (lift _ hz)
    ((eq _ _ hx hy).mp p) ((eq _ _ hy hz).mp q))
end

theorem invariantUp (ht : M.isTrans t) {C R A : (model ht).obj}
    (k : Restricts (inc ht) c r C R) (p : Invariant (model ht) C R A) :
    LocalInvariant M c r t ((inc ht).up A) := by
  haveI : ZF (model ht) := modelZF ht
  let J := inc ht
  refine ⟨?_,fun e => p.2.1 (J.injective (e.trans J.empty.symm)),?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (J.members _ A).mp hx
    exact (k.2.2.1 _).mp (p.1 _ hi)
  intro x y hx hy ix iy e
  let X : (model ht).obj := ⟨x,ix⟩
  let Y : (model ht).obj := ⟨y,iy⟩
  have l := (k.2.2.1 X).mpr hx
  have m := (k.2.2.1 Y).mpr hy
  exact p.2.2 _ _ l m ((k.2.2.2 _ _ l m).mpr e)

def LocalPair (M : Sets.{u}) [ZF M] (c r u x y v : M.obj) :=
  ∀ t, ∀ seed : Seed M u v t,
    let N := model seed.2.1
    let J := inc seed.2.1
    let U : N.obj := ⟨u,seed.param⟩
    ∃ C R X Y, J.up X = x ∧ J.up Y = y ∧ Restricts J c r C R ∧
      EquivalenceOn N C R ∧ Ordinals N U ∧ DescribesRelation N U C R ∧
      @RelativeOD N (modelZF seed.2.1) U U R ∧ @Twin N (modelZF seed.2.1) C R U X Y ∧
      ∃ A I F', @Tests N (modelZF seed.2.1) C R U A ∧ N.Ordinal I ∧ N.Map F' I A ∧
        N.Onto F' I A ∧ ∀ i, N.mem i I → (N.mem X (N.app F' i) ↔ N.mem Y (N.app F' i))

theorem localPair (hc : Cantor M c) (e : EquivalenceOn M c r)
    (h : ReadsGraph M c r u d b l f n) (hx : M.mem x c) (hy : M.mem y c)
    (ne : ¬ M.atPair r x y) (bad : Blind M c r u x y v) : LocalPair M c r u x y v := by
  intro t seed
  let ht := seed.2.1
  let N := model ht
  haveI : ZF N := modelZF ht
  let J := inc ht
  let U : N.obj := ⟨u,seed.param⟩
  let X : N.obj := ⟨x,bad.1 _ seed⟩
  let Y : N.obj := ⟨y,bad.2.1 _ seed⟩
  obtain ⟨C,R,k⟩ := localGraph hc h ht seed.param
  obtain ⟨_,_,_,_,_,read,_⟩ := h.restrict ht seed.param k
  obtain ⟨desc,od⟩ := read.defines k.1 k.2.1
  have l := (k.2.2.1 X).mpr hx
  have m := (k.2.2.1 Y).mpr hy
  have twins : Twin N C R U X Y :=
    ⟨l,m,fun p => ne ((k.2.2.2 _ _ l m).mp p),
      fun a i o => noLocalTest seed bad a o (invariantUp ht k i)⟩
  obtain ⟨A,g⟩ := testsExist (M:=N) C R U
  obtain ⟨I,F',o,q,p⟩ := testEnumeration g
  refine ⟨C,R,X,Y,rfl,rfl,k,k.equiv e,read.1.1,desc,od,twins,A,I,F',g,o,q,p,?_⟩
  intro i hi
  obtain ⟨inv,defn⟩ := (g _).mp (q.2 _ hi).1
  exact twins.2.2.2 _ inv defn

end IU611.Martin
