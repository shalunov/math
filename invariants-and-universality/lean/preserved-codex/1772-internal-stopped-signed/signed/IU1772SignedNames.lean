import IU1772SignedHead
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! A matrix is a set of (ground label, condition) pairs. Its associated
name is built over the given order, before any generic is chosen. -/

variable (P : InternalForcing M) (B : GroundZF M)
def ReadsTable (F : ZFSet.{u}) (R : Code P) :=
  ∀ {G : Set P.Conditions}, Generic P G → ∀ x, x ∈ R.get G ↔
    ∃ p ∈ G, pair x p.val ∈ F

include B in
theorem reify (hx : X ∈ M) (hf : F ∈ M) (sub : F ⊆ prod X P.carrier) :
    ∃ R : Code P, ReadsTable P F R := by
  have m := B.basic.checkFragment P
  have W := ground_space P B
  obtain ⟨D,hd,d⟩ := checkGraph P m hx
  have good := CheckFormula.correct P m.toGroundBase d.1
  have all := (CheckFormula.entry P good (CheckFormula.canonical P m.toGroundBase d)).2.2
  have v := (two hd hf).cons hx
  have test := Test.someIn W (parameter v 0).up.up
    ((Test.edge W Slot.new Slot.new.up.up (parameter v 1).up.up.up).and
      (Test.edge W Slot.new Slot.new.up (parameter v 2).up.up.up))
  obtain ⟨Z,hz,k⟩ := select W (checkName_mem P m hx) v
    (splitTest W input (fun _ a p => ∃ x ∈ X, pair x a ∈ D ∧ pair x p ∈ F) test)
  have read (a p : ZFSet.{u}) : pair a p ∈ Z ↔
      ∃ x ∈ X, a = checkName P x ∧ pair x p ∈ F := by
    rw [k]
    constructor
    · rintro ⟨_,u,_,w,_,eq,x,hx,e,h⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
      exact ⟨x,hx,(CheckFormula.entry P good e).1,h⟩
    · rintro ⟨x,h,rfl,e⟩
      have hp := (pair_mem_prod.mp (sub e)).2
      exact ⟨(mem_checkName P X _).mpr ⟨x,h,p,hp,rfl⟩,_,checkName_mem P m (W.down hx h),_,
        W.down P.carrier_mem hp,rfl,_,h,all _ h,e⟩
  have her : HereditaryName P Z := by
    rw [hereditaryName_iff]
    intro e he
    obtain ⟨x,h,p,hp,rfl⟩ := (mem_checkName P X _).mp ((k _).mp he).1
    exact ⟨_,⟨_,hp⟩,rfl,hereditary_checkName P x⟩
  refine ⟨⟨Z,hz,her⟩,?_⟩
  intro G hG x
  change x ∈ val P G Z ↔ _
  rw [mem_val]
  constructor
  · rintro ⟨a,p,ha,hp,rfl⟩
    obtain ⟨y,_,rfl,e⟩ := (read _ _).mp ha
    rw [val_checkName P G hG.nonempty]
    exact ⟨p,hp,e⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨_,p,(read _ _).mpr ⟨x,(pair_mem_prod.mp (sub h)).1,rfl,h⟩,hp,
      (val_checkName P G hG.nonempty x).symm⟩

variable {P} {G : Set P.Conditions} {Z : Code P}

def memArgs (P : InternalForcing M) (x : ZFSet.{u}) (Z : Code P) :=
  push (checkName P x) (fun _ => Z.raw)

include B in
theorem forcing_entry (hG : Generic P G) (h : ReadsTable P F Z) (hx : x ∈ M) :
    (∃ p ∈ G, Force P p (memArgs P x Z) (.mem 0 1)) ↔ ∃ p ∈ G, pair x p.val ∈ F := by
  have hw : Names P (memArgs P x Z) :=
    Names.more (w := fun _ => Z.raw) (fun _ => ⟨Z.inside,Z.hereditary⟩)
      (checkName_mem P (B.basic.checkFragment P) hx) (hereditary_checkName P x)
  rw [← forcing_truth B hG _ hw]
  change val P G (checkName P x) ∈ Z.get G ↔ _
  rw [val_checkName P G hG.nonempty,h hG]

/-- A cofinal schedule would list these matrices on the raw alphabet.
The bound on each cell uses an actual injection of the cell into t. -/
def Cell (U K a : ZFSet.{u}) := payload U K a
def Bounded (M U t K : ZFSet.{u}) :=
  ∀ a ∈ prod t t, Cell U K a ∈ M ∧ Relative.Below M (Cell U K a) t

def books (M U t : ZFSet.{u}) :=
  ZFSet.sep (fun k => k ∈ M ∧ Bounded M U t k) (powerset (prod (prod t t) U))

theorem books_iff : K ∈ books M U t ↔
    K ⊆ prod (prod t t) U ∧ K ∈ M ∧ Bounded M U t K :=
  mem_sep.trans (and_congr mem_powerset Iff.rfl)

section
variable {A : Type (u+1)} {ctx : Env M A} {d l m s : A → ZFSet.{u}} (W : Space M)
include W

def boundTest (hu : Slot ctx d) (ht : Slot ctx l) (hk : Slot ctx m) (hx : Slot ctx s) :
    Test ctx (fun v => ∀ a ∈ s v, Cell (d v) (m v) a ∈ M ∧
      Relative.Below M (Cell (d v) (m v) a) (l v)) := by
  apply (Test.every W hx ((payloadTest W hu.up.up hk.up.up Slot.new.up Slot.new).and
    (Test.Below W Slot.new ht.up.up)).ex).iff_of
  intro v _
  constructor
  · intro h a ha
    obtain ⟨y,hy,e,b⟩ := h a ha
    dsimp only at e b
    subst y
    exact ⟨hy,b⟩
  · intro h a ha
    exact ⟨_,(h a ha).1,rfl,(h a ha).2⟩

theorem books_mem (hu : U ∈ M) (ht : t ∈ M) : books M U t ∈ M := by
  have h := W.prod ht ht
  obtain ⟨Z,hz,m⟩ := W.power (W.prod h hu)
  have v := (two hu ht).cons h
  obtain ⟨Y,hy,e⟩ := select W hz v
    (boundTest W (parameter v 1) (parameter v 2) input (parameter v 0))
  suffices Y = books M U t by exact this ▸ hy
  apply ZFSet.ext
  intro a
  rw [e,m,books_iff]
  exact ⟨fun ⟨⟨l,r⟩,k⟩ => ⟨r,l,k⟩,fun ⟨r,l,k⟩ => ⟨⟨l,r⟩,k⟩⟩

theorem empty_book (ht : t ∈ M) : (∅ : ZFSet.{u}) ∈ books M U t := by
  have h := empty_mem W ht
  refine books_iff.mpr ⟨fun _ k => (notMem_empty _ k).elim,h,?_⟩
  intro a _
  have e : Cell U ∅ a = ∅ := (eq_empty _).mpr fun _ z => notMem_empty _ (payload_iff.mp z).2
  rw [e]
  exact ⟨h,∅,h,⟨fun _ k => (notMem_empty _ k).elim,fun _ k => (notMem_empty _ k).elim⟩,
    fun _ _ _ k => (notMem_empty _ k).elim⟩
end

end MixedBV.Ground.Relative.Native.Signed
end
