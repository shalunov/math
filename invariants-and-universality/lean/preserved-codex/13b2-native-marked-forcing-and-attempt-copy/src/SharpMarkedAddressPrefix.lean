import SharpMarkedBoundedFormula
import ShuttleMarked
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.Cross
variable {V : ZFCModel.{0}}

def sharpAddressPrefix (V : ZFCModel.{0}) (X R n F : V.obj) : Prop :=
  V.Map F n X ∧
  (∀ i j x y, V.atPair F i x → V.atPair F j y → (V.mem i j ↔ V.atPair R y x)) ∧
  ∀ j x y, V.atPair F j x → V.mem y X → V.atPair R x y → ∃ i, V.atPair F i y

def sharpAddressDiff (V : ZFCModel.{0}) (F G i : V.obj) : Prop :=
  ∃ x y, V.atPair F i x ∧ V.atPair G i y ∧ x ≠ y

theorem sharp_address_diff_def (V : ZFCModel.{0}) (F G i : Nat) :
    V.D (fun s => sharpAddressDiff V (s F) (s G) (s i)) := by
  unfold sharpAddressDiff
  exact D.some (D.some ((D.atPair V (F+2) (i+2) 1).both
    ((D.atPair V (G+2) (i+2) 0).both ((D.equal V 1 0).neg))))

theorem sharp_address_prefix_unique {α X R n F G : V.obj} (square : ordinalSquare V α X R)
    (first : sharpAddressPrefix V X R n F) (second : sharpAddressPrefix V X R n G) : F = G := by
  obtain ⟨fm,fo,fi⟩ := first
  obtain ⟨gm,go,gi⟩ := second
  obtain ⟨D,rD⟩ := V.cut n (push F (V.env G)) (fun s => sharpAddressDiff V (s 1) (s 2) (s 0))
    (sharp_address_diff_def V 1 2 0)
  change ∀ i, V.mem i D ↔ V.mem i n ∧ sharpAddressDiff V F G i at rD
  have refl (x : V.obj) (xX : V.mem x X) : ¬ V.atPair R x x := by
    obtain ⟨a,b,aa,ba,rfl⟩ := (square.2.1 _).mp xX
    intro h
    rcases (pair_lt square aa ba aa ba).mp h with bad|⟨_,bad⟩
    · exact not_self bad
    · exact not_self bad
  have agree (i : V.obj) (in' : V.mem i n) : V.app F i = V.app G i := by
    by_contra neq
    have node := (rD _).mpr ⟨in',_,_,(fm.2 _ in').2,(gm.2 _ in').2,neq⟩
    obtain ⟨j,jD,first⟩ := V.laws.foundation D (nonempty_set node)
    obtain ⟨jn,x,y,jx,jy,ne⟩ := (rD _).mp jD
    have xX := (pair_domain fm jx).2
    have yX := (pair_domain gm jy).2
    have prior (i a b : V.obj) (ij : V.mem i j) (fi : V.atPair F i a) (gi : V.atPair G i b) :
        a = b := Classical.byContradiction fun no =>
      first _ ij ((rD _).mpr ⟨(pair_domain fm fi).1,a,b,fi,gi,no⟩)
    rcases square_line square xX yX with e|xy|yx
    · exact ne e
    · obtain ⟨i,iy⟩ := fi _ _ _ jx yX xy
      have ij := (fo _ _ _ _ iy jx).mpr xy
      have gi' := (gm.2 _ (pair_domain fm iy).1).2
      have eh := prior _ _ _ ij iy gi'
      have ii := (go _ _ _ _ (eh.symm ▸ gi') jy).mp ij
      exact refl _ yX ii
    · obtain ⟨i,ix⟩ := gi _ _ _ jy xX yx
      have ij := (go _ _ _ _ ix jy).mpr yx
      have fi' := (fm.2 _ (pair_domain gm ix).1).2
      have eh := prior _ _ _ ij fi' ix
      have ii := (fo _ _ _ _ (eh ▸ fi') jx).mp ij
      exact refl _ xX ii
  apply V.laws.ext
  intro z
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := fm.1 _ h
    exact (agree i hi).symm ▸ (gm.2 _ hi).2
  · intro h
    obtain ⟨i,hi,rfl⟩ := gm.1 _ h
    exact agree i hi ▸ (fm.2 _ hi).2

theorem sharp_address_order (V : ZFCModel.{0}) {α X R β f x y : V.obj}
    (T : Tape V α X R β f) (hx : V.mem x X) (hy : V.mem y X) :
    V.mem (V.app f x) (V.app f y) ↔ V.atPair R y x := by
  have rule := (T.previous _ _ hy (T.map.2 _ hy).2).2
  constructor
  · intro h
    obtain ⟨z,hz,yz,zx⟩ := (rule _).mp h
    have eq := T.inj _ _ hz hx (map_at T.map zx)
    exact eq ▸ yz
  · intro h
    exact (rule _).mpr ⟨x,hx,h,(T.map.2 _ hx).2⟩

theorem sharp_address_inverse_exists (V : ZFCModel.{0}) {α X R β f : V.obj}
    (T : Tape V α X R β f) :
    ∃ G, sharpAddressPrefix V X R β G ∧
      ∀ i x, V.mem i β → V.mem x X → (V.atPair G i x ↔ V.atPair f x i) := by
  obtain ⟨G,rG⟩ := V.relate β X (V.env f) (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change V.Rel β X G (fun i x => V.atPair f x i) at rG
  obtain ⟨gm,rr⟩ := rG.map (fun i ib => by
    obtain ⟨x,hx,xi⟩ := T.onto _ ib
    exact ⟨x,hx,xi ▸ (T.map.2 _ hx).2,fun y hy e => T.inj _ _ hy hx ((map_at T.map e).trans xi.symm)⟩)
  have read i x (ib : V.mem i β) (hx : V.mem x X) :
      V.atPair G i x ↔ V.atPair f x i := rG.2 _ _ ib hx
  have app (i x : V.obj) (h : V.atPair G i x) : V.app f x = i :=
    map_at T.map ((read _ _ (pair_domain gm h).1 (pair_domain gm h).2).mp h)
  refine ⟨G,⟨gm,?_,?_⟩,read⟩
  · intro i j x y gx gy
    rw [← app _ _ gx,← app _ _ gy]
    exact sharp_address_order V T (pair_domain gm gx).2 (pair_domain gm gy).2
  · intro j x y gx yX xy
    exact ⟨V.app f y,(read _ _ (T.map.2 _ yX).1 yX).mpr (T.map.2 _ yX).2⟩

theorem sharp_address_inverse_restriction {X R β G n : V.obj}
    (T : sharpAddressPrefix V X R β G) (on : V.Ordinal n) (sub : V.sub n β) :
    ∃ F, sharpAddressPrefix V X R n F ∧ sharpAssignmentAgree V n G F := by
  obtain ⟨gm,go,gi⟩ := T
  obtain ⟨F,fm,ag⟩ := sharp_restrict_assignment gm sub
  have into (i y : V.obj) (h : V.atPair F i y) : V.atPair G i y :=
    (ag _ _ (pair_domain fm h).1).mpr h
  refine ⟨F,⟨fm,fun i j x y hx hy => go _ _ _ _ (into _ _ hx) (into _ _ hy),?_⟩,ag⟩
  intro j x y gx yX xy
  obtain ⟨i,iy⟩ := gi _ _ _ (into _ _ gx) yX xy
  have ij := (go _ _ _ _ iy (into _ _ gx)).mpr xy
  have inn := on.1 _ (pair_domain fm gx).1 _ ij
  exact ⟨i,(ag _ _ inn).mp iy⟩
end IU13B2.Dyadic.InternalTree.Loom
