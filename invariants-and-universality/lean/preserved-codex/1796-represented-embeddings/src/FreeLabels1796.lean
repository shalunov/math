import Interpretations1796

/-! A single ground alphabet for all finite rational combinations.
Closure is proved on the fragment. The coefficients of the eventual
seminorm will be read at the generic. -/
noncomputable section
namespace IU1796.Selector
open Cardinal Filter IU1631 IU1794.Extension FixedCardinal FixedCardinal.SectionHost
universe u
abbrev Vec := Label.{u} →₀ ℚ
abbrev Row := Vec.{u} → ℚ → C.{u}

theorem vec_size : #Vec.{u} = K.{u} := by
  have inf : Infinite Label.{u} := aleph0_le_mk_iff.mp
    (fixedK_uncountable.le.trans_eq (mk_ord_toType K).symm)
  rw [Vec,mk_finsupp_lift_of_infinite,mk_ord_toType,lift_uzero,Cardinal.mkRat,lift_aleph0,
    max_eq_left fixedK_uncountable.le]

def addr : Label.{u} ≃ Vec.{u} := (Cardinal.eq.mp ((mk_ord_toType K).trans vec_size.symm)).some

def basis (i : Label.{u}) : Vec.{u} := Finsupp.single i 1

structure Closed (M : Hull.{u}) : Prop where
  zero : Has M (0 : Vec.{u})
  sum : ∀ i j : Vec.{u}, Has M i → Has M j → Has M (i+j)
  rat : ∀ (q : ℚ) (i : Vec.{u}), Has M i → Has M (q • i)
  one : ∀ i : Label.{u}, Has M i → Has M (basis i)
  get : ∀ i : Label.{u}, Has M i → Has M (addr i)
  put : ∀ i : Vec.{u}, Has M i → Has M (addr.symm i)

theorem closed : ∀ᶠ M in club, Closed.{u} M := by
  filter_upwards [has (0 : Vec.{u}),
    diagonalS fun i : Vec.{u} => diagonalS fun j : Vec.{u} => has (i+j),
    countably fun q : ℚ => diagonalS fun i : Vec.{u} => has (q • i),
    diagonalS fun i => (has (basis i)).and (has (addr i)),
    diagonalS fun i => has (addr.symm i)] with M z a r b p
  exact ⟨z,fun i j hi hj => a i hi j hj,r,fun i hi => (b i hi).1,fun i hi => (b i hi).2,p⟩

variable {M : Hull.{u}} {G : Generic M C.{u}} (h : Closed M)

def carrier (h : Closed M) : Submodule ℚ Vec.{u} where
  carrier := {x | Has M x}
  zero_mem' := h.zero
  add_mem' := fun {x y} => h.sum x y
  smul_mem' := h.rat

def labels (h : Closed M) : Trace M Label.{u} ≃ ↥(carrier h) where
  toFun i := ⟨addr i.val,h.get _ i.property⟩
  invFun i := ⟨addr.symm i.val,h.put _ i.property⟩
  left_inv _ := Subtype.ext (addr.symm_apply_apply _)
  right_inv _ := Subtype.ext (addr.apply_symm_apply _)

def plus (i j : Trace M Label.{u}) := (labels h).symm (labels h i + labels h j)
def scale (q : ℚ) (i : Trace M Label.{u}) := (labels h).symm (q • labels h i)
def gen (i : Trace M Label.{u}) := (labels h).symm ⟨basis i.val,h.one _ i.property⟩

def plusAt (i j k : Label.{u}) : C.{u} := Ground (addr.symm (addr i + addr j) = k) C
def scaleAt (q : ℚ) (i k : Label.{u}) : C.{u} := Ground (addr.symm (q • addr i) = k) C

theorem arith :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M,
      (Has M plusAt.{u} ∧ ∀ i j k : Trace M Label.{u},
        G.holds (plusAt i.val j.val k.val) ↔ plus h i j = k) ∧
      (Has M scaleAt.{u} ∧ ∀ (q : ℚ) (i k : Trace M Label.{u}),
        G.holds (scaleAt q i.val k.val) ↔ scale h q i = k) := by
  have a (i j k : Label.{u}) := truth_ground (B := C.{u}) (addr.symm (addr i + addr j) = k)
  have s (q : ℚ) (i k : Label.{u}) := truth_ground (B := C.{u}) (addr.symm (q • addr i) = k)
  unfold Truth at a s
  filter_upwards [has plusAt.{u},has scaleAt.{u},
    diagonalS fun i => diagonalS fun j => diagonalS (a i j),
    countably fun q => diagonalS fun i => diagonalS (s q i)]
    with M ha hs x y G h
  exact ⟨⟨ha,fun i j k =>
    by rw [← Subtype.val_inj]; exact x _ i.property _ j.property _ k.property G⟩,
    ⟨hs,fun q i k => by rw [← Subtype.val_inj]; exact y q _ i.property _ k.property G⟩⟩

end IU1796.Selector
