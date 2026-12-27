import J821Optimal
import IU823Interpret

/-! Cone content, §8.11.1. Every integer below is interpreted in M. We use
strict upper dyadic cuts for the two infima, so no completeness of an
external number system (especially at nonstandard precision) is needed.
A is a set of ordered pairs of degrees and reals, i.e. the incidence
relation of the given family. Only restrictions to these pairs are read. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


def Member (M : Model.{u}) (F : M.obj) (a r : Real M) :=
  M.mem (M.ordered (degree a) r.v) F

def Covers (M : Model.{u}) (F : M.obj) (b U : Real M) :=
  ∀ r, Member M F b r → OpenAt U 0 r

def Beyond (M : Model.{u}) (F : M.obj) (c U : Real M) :=
  ∀ x, TLe c x → Covers M F x U

/-- The open has mass at most a/2^k. At depth n the internal number of
distinct hit cylinders has denominator 2^n. -/
def Cap (U : Real M) (k a : N M) :=
  ∀ n, stretch (charge U 0 n) k ≤ stretch a n

def OuterCap (M : Model.{u}) (F : M.obj) (k a : N M) :=
  ∃ c U : Real M, Beyond M F c U ∧ Cap U k a

/-- A clopen in the increasing exhaustion is named by its length-n
truth table with population count. The finite table is a binary mask
on the canonical words, not a list with multiplicities. -/
def CE (b U : Real M) :=
  ∃ h : Fn M, Computes (bit b) h ∧
    ∀ n, ExactMask (lo (h n)) n (stage U 0 n) ∧ hi (h n) = charge U 0 n

/-- A mass name brackets the measure between a/2^k and (a+1)/2^k.
The lower bound is witnessed by a clopen stage. At dyadic ties either
an attained left endpoint or equality at the right endpoint works. -/
def Digit (U : Real M) (k a : N M) :=
  (∃ n, Reaches U 0 k a n) ∧ Cap U k (S a)

def Named (b U : Real M) :=
  ∃ d : Fn M, Computes (bit b) d ∧ ∀ k, Digit U k (d k)

def Admissible (b U : Real M) := CE b U ∧ Named b U

def LocalCap (M : Model.{u}) (F : M.obj) (b : Real M) (k a : N M) :=
  ∃ U : Real M, Covers M F b U ∧ Admissible b U ∧ Cap U k a

/-- Strict cut at a/2^k by refinement of the internal grid. -/
def Less (P : N M → N M → Prop) (k a : N M) :=
  ∃ t b, b < stretch a t ∧ P (plus k t) b

def Delta (M : Model.{u}) (F : M.obj) := Less (OuterCap M F)
def Sb (M : Model.{u}) (F : M.obj) (b : Real M) := Less (LocalCap M F b)

theorem memberD (F : M.obj) (u : RV A x) (r : RV A y) :
    D A (fun z => Member M F (x z) (y z)) :=
  ((V.degree u).ord r.v).mem (V.const F)

theorem coversD (F : M.obj) (u : RV A x) (w : RV A y) :
    D A (fun z => Covers M F (x z) (y z)) := by
  apply D.allR
  let r := RV.view (V.last A)
  exact (memberD F u.up r).imp (openD w.up (Num.const _) r)

theorem beyondD (F : M.obj) (u : RV A x) (w : RV A y) :
    D A (fun z => Beyond M F (x z) (y z)) := by
  apply D.allR
  let r := RV.view (V.last A)
  exact (D.TLe u.up r).imp (coversD F r w.up)

theorem capD (u : RV A x) (p : Num A i) (q : Num A j) :
    D A (fun z => Cap (x z) (i z) (j z)) := by
  apply D.allN
  let n := Num.norm (V.last A)
  exact (stretchD (chargeD u.up (Num.const 0) n) p.up).le (stretchD q.up n)

theorem outerD (F : M.obj) (p : Num A i) (q : Num A j) :
    D A (fun z => OuterCap M F (i z) (j z)) := by
  apply D.exR; apply D.exR
  let r := RV.view (V.last A.up)
  exact (beyondD F (RV.view (V.last A)).up r).and (capD r p.up.up q.up.up)

theorem digitD (u : RV A x) (p : Num A i) (q : Num A j) :
    D A (fun z => Digit (x z) (i z) (j z)) := by
  apply D.and _ (capD u p q.s)
  apply D.exN
  exact reachesD u.up (Num.const _) p.up q.up (Num.norm (V.last _))

theorem exists_digit (U : Real M) (k : N M) : ∃ a, Digit U k a := by
  obtain ⟨n,a,p,q⟩ := near_stage U 0 k
  refine ⟨a,⟨n,p⟩,fun j => ?_⟩
  exact (total _ _).resolve_right fun e => q ⟨j,le_of_lt e⟩

def digit (U : Real M) (k : N M) := minim (Digit U k)

theorem digit_spec (U : Real M) (k : N M) : Digit U k (digit U k) :=
  (min_spec (P:=Digit U k) (fun a => digitD (RV.const _) (Num.const _) a)
    (exists_digit U k)).1

theorem digitNum (u : RV A x) (p : Num A i) :
    Num A (fun z => digit (x z) (i z)) := by
  apply minD
  exact digitD u.up p.up (Num.norm (V.last _))

def cell (U : Real M) (n : N M) :=
  minim (fun m => ExactMask m n (stage U 0 n))

theorem tableD (u : RV A x) (p : Num A i) (q : Num A j) :
    D A (fun z => ExactMask (j z) (i z) (stage (x z) 0 (i z))) := by
  apply D.allN
  let w := Num.norm (V.last A)
  apply D.iff (maskD q.up w)
  exact hitD u.up (Num.const _) p.up w

theorem cell_spec (U : Real M) (n : N M) : ExactMask (cell U n) n (stage U 0 n) :=
  (min_spec (P:=fun m => ExactMask m n (stage U 0 n))
    (fun a => tableD (RV.const _) (Num.const _) a) (exact_mask (stageR _ _ _) _)).1

theorem cellNum (u : RV A x) (p : Num A i) :
    Num A (fun z => cell (x z) (i z)) := by
  apply minD
  exact tableD u.up p.up (Num.norm (V.last _))

def names (U : Real M) (i : N M) :=
  cp (cp (cell U i) (charge U 0 i)) (digit U i)

theorem namesD (u : RV A x) (p : Num A i) :
    Num A (fun z => names (x z) (i z)) :=
  ((cellNum u p).cp (chargeD u (Num.const 0) p)).cp (digitNum u p)

theorem admissible_of_names {b U : Real M} (h : Computes (bit b) (names U)) :
    Admissible b U := by
  refine ⟨⟨_,h.left,fun n => ?_⟩,⟨_,h.right,fun i => ?_⟩⟩
  · simp only [names,lo_cp,hi_cp,cell_spec,and_self]
  · simp only [names,hi_cp,digit_spec]

theorem admissible_mono {b c U : Real M} (h : Admissible b U) (e : TLe b c) :
    Admissible c U := by
  obtain ⟨⟨f,u,v⟩,⟨g,p,q⟩⟩ := h
  exact ⟨⟨f,Computes.trans e u,v⟩,⟨g,Computes.trans e p,q⟩⟩

end IU8111
