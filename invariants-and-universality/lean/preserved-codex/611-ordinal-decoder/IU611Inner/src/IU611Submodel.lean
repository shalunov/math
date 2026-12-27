import IU611Operations

/-! The actual membership substructure. All arbitrary choices of
Skolem notation below are for unique sets, by extensionality. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}

abbrev Obj (M : Sets.{u}) [ZF M] (a : M.obj) := {x // Inner M a x}

theorem edgeDown (ha : M.isTrans a) (hf : Inner M a f) (h : M.atPair f x y) :
    Inner M a y :=
  ((hf.down ha h).down ha (show M.mem (M.pair x y) (M.ordered x y) from
    (z.pair_spec ..).mpr (.inr rfl))).down ha ((z.pair_spec ..).mpr (.inr rfl))

theorem getL (ha : M.isTrans a) (hf : Inner M a f) (x : M.obj) : Inner M a (get M f x) := by
  unfold get
  split
  · rename_i h
    obtain ⟨y,hy,k⟩ := h
    rw [z.application _ _ _ hy k]
    exact edgeDown ha hf hy
  exact innerOrdinal ha (emptyOrdinal M)

noncomputable def model (ha : M.isTrans a) : Sets.{u} where
  obj := Obj M a
  mem x y := M.mem x.val y.val
  empty := ⟨_,innerOrdinal ha (emptyOrdinal M)⟩
  pair x y := ⟨_,pairL x.property y.property⟩
  sUnion x := ⟨_,unionL ha x.property⟩
  power x := ⟨_,(Classical.choose_spec (powerL ha x.property)).1⟩
  app f x := ⟨_,getL ha f.property x.val⟩
  omega := ⟨_,innerOrdinal ha (omegaOrdinal M)⟩
  omegaOne := ⟨_,(Classical.choose_spec (firstL ha)).1⟩
  omegaTwo := ⟨_,innerOrdinal ha (emptyOrdinal M)⟩
  K := ⟨_,innerOrdinal ha (emptyOrdinal M)⟩

def inc (ha : M.isTrans a) : Inclusion (model ha) M where
  up x := x.val
  injective := Subtype.ext
  members x b := ⟨fun h => ⟨⟨x,b.property.down ha h⟩,h,rfl⟩,fun ⟨_,k,e⟩ => e ▸ k⟩

variable (ha : M.isTrans a)

theorem upHolds (s : Nat → (model ha).obj) (φ : Formula) :
    φ.holds (model ha).mem s ↔ InL M a φ (fun i => (inc ha).up (s i)) := by
  induction φ generalizing s with
  | eq i j => exact ⟨congrArg (inc ha).up,(inc ha).injective⟩
  | mem i j | bot => rfl
  | imp φ ψ ih jh => exact imp_congr (ih s) (jh s)
  | all φ ih =>
    have aux (x : (model ha).obj) : (fun i => (inc ha).up (push x s i)) =
        push ((inc ha).up x) (fun i => (inc ha).up (s i)) := by funext i;cases i <;> rfl
    constructor
    · intro h x hx
      have k := (ih _).mp (h ⟨_,hx⟩)
      rw [aux ⟨x,hx⟩] at k
      exact k
    intro h x
    apply (ih _).mpr
    rw [aux]
    exact h _ x.property

theorem upPush (s : Nat → (model ha).obj) (x : (model ha).obj) :
    (fun i => (inc ha).up (push x s i)) =
      push ((inc ha).up x) (fun i => (inc ha).up (s i)) := by funext i; cases i <;> rfl

theorem innerMap (f b c : (model ha).obj) :
    (model ha).Map f b c ↔ M.Map ((inc ha).up f) ((inc ha).up b) ((inc ha).up c) := by
  constructor
  · intro h
    have eval (x) (hx : (model ha).mem x b) :
        M.app ((inc ha).up f) ((inc ha).up x) = (inc ha).up ((model ha).app f x) := by
      apply z.application _ _ _ (h.2 _ hx).2
      intro y hy
      have hy' := edgeDown ha f.property hy
      obtain ⟨u,_,e⟩ := h.1 _ (show (model ha).atPair f x ⟨_,hy'⟩ from hy)
      have k := orderedEq.mp (congrArg (inc ha).up e :
        M.ordered ((inc ha).up x) y = M.ordered ((inc ha).up u)
          ((inc ha).up ((model ha).app f u)))
      obtain rfl := (inc ha).injective k.1
      exact k.2
    constructor
    · intro u hu
      obtain ⟨y,hy,rfl⟩ := ((inc ha).members _ _).mp hu
      obtain ⟨x,hx,rfl⟩ := h.1 _ hy
      exact ⟨_,(inc ha).mem.mpr hx,by rw [eval x hx];rfl⟩
    intro u hu
    obtain ⟨x,hx,rfl⟩ := ((inc ha).members _ _).mp hu
    rw [eval x hx]
    exact h.2 _ hx
  intro h
  have eval (x) (hx : (model ha).mem x b) :
      (inc ha).up ((model ha).app f x) = M.app ((inc ha).up f) ((inc ha).up x) :=
    getMap h ((inc ha).mem.mpr hx)
  constructor
  · intro u hu
    obtain ⟨x,hx,e⟩ := h.1 _ ((inc ha).mem.mpr hu)
    obtain ⟨i,hi,rfl⟩ := ((inc ha).members _ _).mp hx
    rw [←eval i hi] at e
    exact ⟨_,hi,(inc ha).injective e⟩
  intro x hx
  have k := h.2 _ ((inc ha).mem.mpr hx)
  rw [←eval x hx] at k
  exact k

theorem innerShort (b : (model ha).obj) :
    Short M a ((inc ha).up b) ↔ (model ha).AtMost b (model ha).omega := by
  constructor
  · rintro ⟨f,hf,hm,k⟩
    refine ⟨⟨_,hf⟩,(innerMap ha _ _ _).mpr hm,fun x y hx hy e => ?_⟩
    have eq : get M f ((inc ha).up x) = get M f ((inc ha).up y) := congrArg (inc ha).up e
    rw [getMap hm ((inc ha).mem.mpr hx),getMap hm ((inc ha).mem.mpr hy)] at eq
    exact (inc ha).injective (k _ _ hx hy eq)
  rintro ⟨f,hm,k⟩
  have h := (innerMap ha _ _ _).mp hm
  refine ⟨_,f.property,h,fun x y hx hy e => ?_⟩
  obtain ⟨i,hi,rfl⟩ := ((inc ha).members _ _).mp hx
  obtain ⟨j,hj,rfl⟩ := ((inc ha).members _ _).mp hy
  refine congrArg (inc ha).up (k _ _ hi hj ((inc ha).injective ?_))
  exact (getMap h ((inc ha).mem.mpr hi)).trans (e.trans (getMap h ((inc ha).mem.mpr hj)).symm)

theorem innerOrdinalIff (b : (model ha).obj) :
    M.Ordinal ((inc ha).up b) ↔ (model ha).Ordinal b := by
  refine ⟨fun k => ⟨(inc ha).trans.mp k.1,fun x hx =>
    (inc ha).trans.mp (k.2.1 _ ((inc ha).mem.mpr hx)),?_⟩,(inc ha).ordinal⟩
  intro x y hx hy
  exact (k.2.2 _ _ ((inc ha).mem.mpr hx) ((inc ha).mem.mpr hy)).imp
    (inc ha).injective (Or.imp (inc ha).mem.mp (inc ha).mem.mp)

end IU611.L
