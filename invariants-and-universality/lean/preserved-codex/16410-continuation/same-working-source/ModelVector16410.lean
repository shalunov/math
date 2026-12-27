import ResidueGraphs16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410
open ZFCModel Modulus
universe u
variable {M : ZFCModel.{u}} {P : Modulus M} {A : M.obj} {X : Type u} {C : M.Ctx X}

structure Vec (P : Modulus M) (A : M.obj) where
  code : M.obj
  map : M.Map code A P.p.val

namespace Vec
def atI (v : Vec P A) (x : M.obj) := P.read (M.ev v.code x)

theorem at_eq (v : Vec P A) {x} (h : M.mem x A) : (v.atI x).n.val=M.ev v.code x := by
  have u := ev_mem v.map h
  let r := R.mk (P := P) ⟨_,M.omega_ord.1 _ P.p.nat _ u⟩ u
  exact congrArg (fun q : P.R => q.n.val) (read_val r)

theorem eq {v w : Vec P A} (h : v.code = w.code) : v=w := by
  cases v; cases w; cases h; rfl

theorem ext {v w : Vec P A} (h : ∀ i, M.mem i A → v.atI i=w.atI i) : v=w := by
  apply eq; apply M.map_ext v.map w.map
  intro i m
  rw [←ev_map v.map m,←ev_map w.map m,←v.at_eq m,←w.at_eq m,h i m]

theorem represent (A : M.obj) (f : M.obj → P.R) (h : DR (singleC M) f) :
    ∃ v : Vec P A, ∀ x, M.mem x A → v.atI x=f x := by
  obtain ⟨r,k,e⟩ := M.func A P.p.val (fun x => (f x).n.val) (DF.valN h.nat)
    (fun x _ => (f x).lt)
  exact ⟨⟨r,k⟩,fun x m => by
    change P.read (M.ev r x)=f x
    rw [e x m,read_val]⟩

def ofFn (A : M.obj) (f : M.obj → P.R) (h : DR (singleC M) f) : Vec P A :=
  Classical.choose (represent A f h)
theorem ofFn_at (f : M.obj → P.R) (h : DR (singleC M) f) {x} (m : M.mem x A) :
    (ofFn A f h).atI x=f x := Classical.choose_spec (represent A _ h) _ m

instance : Zero (Vec P A) := ⟨ofFn A (fun _ => 0) (DR.const _ _)⟩
instance : Add (Vec P A) := ⟨fun v w => ofFn A (fun x => v.atI x+w.atI x)
  (by unfold atI; res16410)⟩
instance : Neg (Vec P A) := ⟨fun v => ofFn A (fun x => -v.atI x) (by unfold atI; res16410)⟩
def scale (n : M.N) (v : Vec P A) := ofFn A (fun x => times n (v.atI x))
  (by unfold atI; res16410)

theorem zero_at {i} (h : M.mem i A) : (0 : Vec P A).atI i = 0 := ofFn_at _ _ h
theorem add_at (v w : Vec P A) {i} (h : M.mem i A) :
    (v+w).atI i = v.atI i+w.atI i := ofFn_at _ _ h
theorem neg_at (v : Vec P A) {i} (h : M.mem i A) :
    (-v).atI i = -v.atI i := ofFn_at _ _ h
theorem scale_at (n : M.N) (v : Vec P A) {i} (h : M.mem i A) :
    (scale n v).atI i = times n (v.atI i) := ofFn_at _ _ h

instance : AddCommGroup (Vec P A) where
  add_comm x y := by apply ext; intro i h; rw [add_at _ _ h,add_at _ _ h,add_comm]
  add_assoc x y z := by
    apply ext; intro i h; simp only [add_at _ _ h,add_assoc]
  add_zero x := by apply ext; intro i h; rw [add_at _ _ h,zero_at h,add_zero]
  zero_add x := by apply ext; intro i h; rw [add_at _ _ h,zero_at h,zero_add]
  neg_add_cancel x := by apply ext; intro i h; rw [add_at _ _ h,neg_at _ h,neg_add_cancel,zero_at h]
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem scale0 (v : Vec P A) : scale 0 v = 0 := by
  apply ext; intro i h; rw [scale_at _ _ h,tzero,zero_at h]
theorem scale1 (v : Vec P A) : scale 1 v = v := by
  apply ext; intro i h; rw [scale_at _ _ h,t_one]
theorem scaleS (n : M.N) (v : Vec P A) : scale n.next v=scale n v+v := by
  apply ext; intro i h; rw [scale_at _ _ h,add_at _ _ h,scale_at _ _ h,tstep]
theorem scaleP (v : Vec P A) : scale P.p v = 0 := by
  apply ext; intro i h; rw [scale_at _ _ h,tperiod,zero_at h]
theorem scale_add (a b : P.R) (v : Vec P A) :
    scale (a+b).n v=scale a.n v+scale b.n v := by
  apply ext; intro i h; rw [add_at _ _ h,scale_at _ _ h,scale_at _ _ h,scale_at _ _ h,scalar_add]
theorem scale_neg (a : P.R) (v : Vec P A) :
    scale (-a).n v= -scale a.n v := by
  apply ext; intro i h; rw [scale_at _ _ h,neg_at _ h,scale_at _ _ h,scalar_neg]

def read (P : Modulus M) (A x : M.obj) : Vec P A := by
  classical
  exact if h : M.Map x A P.p.val then ⟨x,h⟩ else 0
@[simp] theorem read_code (v : Vec P A) : read P A v.code=v := by
  apply eq; unfold read; rw [dite_eq_left v.map]
def space (P : Modulus M) (A : M.obj) := Classical.choose (M.map_space A P.p.val)
theorem mem_space (P : Modulus M) (A x : M.obj) : M.mem x (space P A) ↔ M.Map x A P.p.val :=
  Classical.choose_spec (M.map_space A P.p.val) x
theorem valid (v : Vec P A) : M.mem v.code (space P A) := (mem_space _ _ _).mpr v.map
end Vec
end IU16410
