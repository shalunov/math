import IU611Refine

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


variable {u : M.obj}

def Grid (M : Sets.{u}) (r s g : M.obj) :=
  ∀ w, M.mem w g ↔ ∃ p q, M.mem p s ∧ M.mem q s ∧ Link M r p q ∧ Product M p q w

theorem gridExists (k : BadSet M c r u a) (h : Conditions M u a s) (l : Product M c c t) :
    ∃ g, Grid M r s g ∧ M.sub g (M.power t) := by
  let P := fun w => ∃ p q, M.mem p s ∧ M.mem q s ∧ Link M r p q ∧ Product M p q w
  obtain ⟨g,w⟩ := separate (M.power t) (P:=P) (by unfold P Link Product;repeat' foStep)
  refine ⟨g,fun i => (w _).trans (and_iff_right_of_imp ?_),fun _ m => ((w _).mp m).1⟩
  rintro ⟨p,q,hp,hq,_,d⟩
  apply (z.power_spec ..).mpr
  intro x hx
  obtain ⟨_,_,e,b,rfl⟩ := (d _).mp hx
  exact (l _).mpr ⟨_,_,conditionReal k h hp _ e,conditionReal k h hq _ b,rfl⟩

omit z in
theorem productSub (h : Product M a b w) (k : Product M p q v)
    (ha : M.sub a p) (hb : M.sub b q) : M.sub w v := by
  intro i hi
  obtain ⟨_,_,e,b,rfl⟩ := (h _).mp hi
  exact (k _).mpr ⟨_,_,ha _ e,hb _ b,rfl⟩

def Locks (M : Sets.{u}) (w i j k : M.obj) :=
  ∀ x y, M.atPair w x y → M.atPair x i j ∧ M.atPair y i k

def Decides (M : Sets.{u}) (w i : M.obj) :=
  ∃ j k, M.mem j M.two ∧ M.mem k M.two ∧ Locks M w i j k

def Apart (M : Sets.{u}) (w : M.obj) :=
  ∃ i j k, M.mem i M.omega ∧ M.mem j M.two ∧ M.mem k M.two ∧ j ≠ k ∧ Locks M w i j k

theorem gridCut (hc : Cantor M c) (k : BadSet M c r u a) (h : Conditions M u a s)
    (l : Grid M r s g) (hp : M.mem p s) (hq : M.mem q s) (hw : Product M p q w)
    (hx : M.mem x p) (hy : M.mem y q) (e : M.atPair r x y) (hi : M.mem i M.omega) :
    ∃ v, M.mem v g ∧ M.sub v w ∧ Locks M v i (M.app x i) (M.app y i) := by
  obtain ⟨p',b,d,t,cut⟩ := cutAt hc k h hp hx hi
  obtain ⟨q',j,f,n,pin⟩ := cutAt hc k h hq hy hi
  obtain ⟨v,prod⟩ := productExists p' q'
  refine ⟨v,(l _).mpr ⟨_,_,b,j,⟨_,_,t,n,e⟩,prod⟩,productSub prod hw d f,?_⟩
  intro x y m
  obtain ⟨_,_,u,o,eq⟩ := (prod _).mp m
  obtain ⟨rfl,rfl⟩ := orderedEq.mp eq
  exact ⟨cut _ u,pin _ o⟩

theorem denseDecides (hc : Cantor M c) (k : BadSet M c r u a) (h : Conditions M u a s)
    (l : Grid M r s g) (hi : M.mem i M.omega) :
    ∃ d, Dense M g d ∧ ∀ w, M.mem w d → Decides M w i := by
  obtain ⟨d,m⟩ := separate g (P:=fun w => Decides M w i) (by unfold Decides Locks;repeat' foStep)
  refine ⟨_,⟨fun _ e => ((m _).mp e).1,?_⟩,fun _ e => ((m _).mp e).2⟩
  intro w hw
  obtain ⟨p,q,hp,hq,⟨x,y,hx,hy,e⟩,z⟩ := (l _).mp hw
  obtain ⟨v,hv,t,o⟩ := gridCut hc k h l hp hq z hx hy e hi
  exact ⟨_,(m _).mpr ⟨hv,_,_,(((hc _).mp (conditionReal k h hp _ hx)).2 _ hi).1,
    (((hc _).mp (conditionReal k h hq _ hy)).2 _ hi).1,o⟩,t⟩

theorem denseApart (hc : Cantor M c) (e : EquivalenceOn M c r)
    (od : OD M u u r) (k : BadSet M c r u a) (h : Conditions M u a s) (l : Grid M r s g) :
    ∃ d, Dense M g d ∧ ∀ w, M.mem w d → Apart M w := by
  obtain ⟨d,m⟩ := separate g (P:=Apart M) (by unfold Apart Locks;repeat' foStep)
  refine ⟨_,⟨fun _ e => ((m _).mp e).1,?_⟩,fun _ e => ((m _).mp e).2⟩
  intro w hw
  obtain ⟨p,q,hp,hq,t,z⟩ := (l _).mp hw
  obtain ⟨x,y,hx,hy,v,ne⟩ := distinctLink hc e od k h hp hq t
  have xc := conditionReal k h hp _ hx
  have yc := conditionReal k h hq _ hy
  obtain ⟨i,hi,diff⟩ := diffBit hc xc yc ne
  obtain ⟨b,hb,bw,o⟩ := gridCut hc k h l hp hq z hx hy v hi
  exact ⟨_,(m _).mpr ⟨hb,_,_,_,hi,(((hc _).mp xc).2 _ hi).1,
    (((hc _).mp yc).2 _ hi).1,diff,o⟩,bw⟩

def AllDense (M : Sets.{u}) (g b : M.obj) := ∀ d, M.mem d b ↔ Dense M g d

theorem allDenseExists (g : M.obj) : ∃ b, AllDense M g b ∧ M.sub b (M.power g) := by
  obtain ⟨b,l⟩ := separate (M.power g) (P:=Dense M g) (by unfold Dense;repeat' foStep)
  exact ⟨_,fun _ => (l _).trans (and_iff_right_of_imp
    (fun k => (z.power_spec ..).mpr k.1)),fun _ k => ((l _).mp k).1⟩

end IU611.Hjorth
