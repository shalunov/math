import IU4101Transfer
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U]

def Run (w B C c T A L M x y : V) :=
  row C c y ∧ ∃ t, Eval w B A L x t ∧ ∀ k, k ∈ w → (row T k y ↔ Reads w M t k)

def evalF (w B E L x t : Nat) := both (subF t w)
  (.all (.imp (.mem 0 (w+1)) (iffF (.mem 0 (t+1))
    (nodeF (B+1) (E+1) (L+1) (x+1) (t+1) 0))))
def readsF (w M t k : Nat) :=
  ex (both (.mem 0 (w+1)) (both (valF (M+1) (k+1) 0) (.mem 0 (t+1))))
def runF (w B C c T A L M x y : Nat) :=
  both (rowF C c y) (ex (both (evalF (w+1) (B+1) (A+1) (L+1) (x+1) 0)
    (.all (.imp (.mem 0 (w+2)) (iffF (rowF (T+2) 0 (y+2)) (readsF (w+2) (M+2) 1 0))))))

theorem evalS (s : Nat → V) (w B E L x t : Nat) :
    sat (evalF w B E L x t) s ↔ Eval (s w) (s B) (s E) (s L) (s x) (s t) := by
  simp only [evalF,Eval,andS,subS,sat,iffS,nodeS,Node,push]
theorem readsS (s : Nat → V) (w M t k : Nat) :
    sat (readsF w M t k) s ↔ Reads (s w) (s M) (s t) (s k) := by
  simp only [readsF,Reads,exS,andS,valS,sat,push]
theorem runS (s : Nat → V) (w B C c T A L M x y : Nat) :
    sat (runF w B C c T A L M x y) s ↔
      Run (s w) (s B) (s C) (s c) (s T) (s A) (s L) (s M) (s x) (s y) := by
  simp only [runF,Run,andS,rowS,exS,evalS,readsS,iffS,sat,push]

theorem graphOfRun (H : ZF V) {w X B C c T A L M : V}
    (fn : ∀ x, x ∈ X → ∃ y, ∀ z, Run w B C c T A L M x z ↔ z = y) :
    ∃ f, graph f (el X) (row C c) ∧
      ∀ x y, val f x y ↔ x ∈ X ∧ Run w B C c T A L M x y :=
  makeGraph (A := el X) H ⟨X,fun _ => Iff.rfl⟩ (Run w B C c T A L M)
    (ex (both (pairF 1 2 0) (runF 3 4 5 6 7 8 9 10 2 0)))
    (push w (push B (push C (push c (push T (push A (push L fun _ => M)))))))
    (by intros; simp only [exS,andS,pairS,runS,push]) (fun _ _ _ h => h.1) fn

/-- Exactly the input and output comparison tests to be identified for
the fixed real presentations. Raw spaces may have new points in V. -/
structure Agreement (i : U → V) (w X B R b C E c T : U)
    (X' B' R' C' E' T' : V) : Prop where
  input : ∀ x, x ∈ X → i x ∈ X'
  output : ∀ y, row C c y → row C' (i c) (i y)
  basis : ∀ x, x ∈ X → ∀ j, j ∈ w → (row B' (i j) (i x) ↔ row B j x)
  target : ∀ y, row C c y → ∀ j, j ∈ w → (row T' (i j) (i y) ↔ row T j y)
  raw : ∀ x y, x ∈ X → y ∈ X →
    (meet R' (i b) (i x) (i y) ↔ meet R b x y)
  eqv : ∀ y z, row C c y → row C c z →
    (rel E' (i c) (i y) (i z) ↔ rel E c y z)

def OnCode (w B T f A L M : V) :=
  ∀ x y, val f x y → ∃ t, Eval w B A L x t ∧
    ∀ k, k ∈ w → (row T k y ↔ Reads w M t k)

/-- Downward totality and correctness for a fixed countable code.
The inner recompilation uses replacement. No graph of the larger
universe, or restriction of such a graph, is a parameter in its formula. -/
theorem reflectReduction (H : ZF V) (h : ZF U) {i : U → V} (J : Initial i)
    {w X B R b C E c T A L M levels clash : U}
    {X' B' R' C' E' T' Y' f : V}
    (agree : Agreement i w X B R b C E c T X' B' R' C' E' T')
    (ma : Matrix w A) (ml : Matrix w L) (mm : Matrix w M) (lev : Matrix w levels)
    (wf : Founded (i w) (i A))
    (inner : Dictionary w levels clash C c T)
    (outer : Dictionary (i w) (i levels) (i clash) C' (i c) T')
    (car : ∀ y, y ∈ Y' ↔ row C' (i c) y) (basis : Basic (i w) Y' T')
    (gf : graph f (el X') (row C' (i c)))
    (code' : OnCode (i w) B' T' f (i A) (i L) (i M))
    (correct : ∀ x y u v, val f x u → val f y v →
      (meet R' (i b) x y ↔ rel E' (i c) u v)) :
    ∃ d, Reduction w X B R b C E c T d ∧
      OnCode w B T d A L M ∧ ∀ x y, val d x y → val f (i x) (i y) := by
  have codeUp (x t : U) (hx : x ∈ X) (ev : Eval w B A L x t) (z : V)
      (iz : val f (i x) z) :
      ∀ k, k ∈ w → (row T' (i k) z ↔ Reads w M t k) := by
    obtain ⟨s,es,outs⟩ := code' _ _ iz
    have same := evalAgreement H (J.matrixUp ma) (J.matrixUp ml) wf es
      (J.evalUp ma ml (agree.basis x hx) ev) (fun _ _ => Iff.rfl)
    subst s
    exact fun k kw => (outs (i k) ((J.mem _ _).mpr kw)).trans (J.readsAbs mm t k)
  have lift (x y : U) (hx : x ∈ X) (r : Run w B C c T A L M x y) :
      val f (i x) (i y) := by
    obtain ⟨hy,t,ev,out⟩ := r
    obtain ⟨z,vz⟩ := total gf (agree.input x hx)
    have zy : z = i y := by
      apply basis.2.2 z (i y) ((car z).mpr (typed gf vz).2)
        ((car (i y)).mpr (agree.output y hy))
      intro u hu
      obtain ⟨k,kw,e⟩ := (J.down w u).mp hu
      subst u
      exact (codeUp x t hx ev z vz k kw).trans
        ((out k kw).symm.trans (agree.target y hy k kw).symm)
    exact zy ▸ vz
  have existsRun (x : U) (hx : x ∈ X) : ∃ y, Run w B C c T A L M x y := by
    obtain ⟨t,ev⟩ := evalExists h ma (J.foundedDown wf) B L x
    obtain ⟨r,sr,kr⟩ := readSet h w M t
    obtain ⟨z,vz⟩ := total gf (agree.input x hx)
    have valid : Admits (i w) (i levels) (i clash) (el (i r)) := by
      refine (outer (i r) (J.subUp sr)).mpr ⟨z,(typed gf vz).2,?_⟩
      intro u hu
      obtain ⟨k,kw,e⟩ := (J.down w u).mp hu
      subst u
      exact (codeUp x t hx ev z vz k kw).trans
        ((kr k kw).symm.trans (J.mem k r).symm)
    have ok := admitsDown (P := el r) J lev (fun j _ => J.mem j r) valid
    obtain ⟨y,hy,b'⟩ := (inner r sr).mp ok
    exact ⟨y,hy,t,ev,fun k kw => (b' k kw).trans (kr k kw)⟩
  obtain ⟨d,gd,ed⟩ := graphOfRun (w := w) (X := X) (B := B) (C := C) (c := c)
    (T := T) (A := A) (L := L) (M := M) h (by
      intro x hx
      obtain ⟨y,v⟩ := existsRun x hx
      exact ⟨y,fun z => ⟨fun l => J.one z y (unique gf (lift x z hx l) (lift x y hx v)),
        fun e => e.symm ▸ v⟩⟩)
  have up (x y : U) (k : val d x y) := lift x y (typed gd k).1 ((ed x y).mp k).2
  have reads : OnCode w B T d A L M := fun x y v => ((ed x y).mp v).2.2
  refine ⟨d,⟨gd,⟨A,L,M,ma,ml,mm,J.foundedDown wf,reads⟩,?_⟩,reads,up⟩
  intro x y u v k l
  exact (agree.raw x y (typed gd k).1 (typed gd l).1).symm.trans
    ((correct _ _ _ _ (up x u k) (up y v l)).trans
      (agree.eqv u v (typed gd k).2 (typed gd l).2))
end IU4101
