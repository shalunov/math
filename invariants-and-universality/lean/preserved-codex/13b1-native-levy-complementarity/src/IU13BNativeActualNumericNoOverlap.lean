import IU13BNativeTypedNumericGame
import IU13BNativeForcedNonoverlap
import IU13BNativeExactNumericGap

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode
open IU13B2.Dyadic.InternalTree.Construction IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped IU13B1.Large IU11121.Forcing IU11121.Extension

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

structure SeparatedFrozenNumericPair (M : ZFCModel.{0}) (π κ B : M.obj) where
  q : M.obj
  S : M.obj
  q' : M.obj
  S' : M.obj
  U : M.obj
  W : M.obj
  pairing : Pairing M q
  pairing' : Pairing M q'
  realS : real M S
  realS' : real M S'
  ground : ∀ l r, real M l → real M r →
    (GameTreeProjects M π κ U l r ↔ M.atPair B l r) ∧
    (GameTreeProjects M π κ W l r ↔ ¬M.atPair B l r)
  disjoint :
    ∀ (E : ZFCModel.{0}) (e : Inclusion M E), ¬ BothBranches E (e.j π) (e.j κ) (e.j U) (e.j W)
  stable :
    ∀ (E : ZFCModel.{0}) (e : Inclusion M E), E.sub E.omegaOne (e.j κ) →
    ∀ l r,
      (NumericGame E (e.j π) (e.j (M.succ M.two)) (e.j q) (e.j S) l r ↔
        GameTreeProjects E (e.j π) (e.j κ) (e.j U) l r) ∧
      (NumericGame E (e.j π) (e.j (M.succ M.two)) (e.j q') (e.j S') l r ↔
        GameTreeProjects E (e.j π) (e.j κ) (e.j W) l r)

theorem separated_frozen_numeric_pair {π κ B : M.obj}
    (grid : Grid M π) (cap : M.sub M.omegaOne κ)
    (yes : Two M (M.atPair B)) (no : Two M (fun l r => ¬M.atPair B l r)) :
    Nonempty (SeparatedFrozenNumericPair M π κ B) := by
  obtain ⟨q,S,U,⟨Fu,du,typedU⟩,pq,rs,base,up⟩ := typed_numeric_game_tree_of_two grid yes cap
  obtain ⟨q',S',W,⟨Fw,dw,typedW⟩,pq',rs',base',up'⟩ := typed_numeric_game_tree_of_two grid no cap
  have ground l r (lr : real M l) (rr : real M r) :
      (GameTreeProjects M π κ U l r ↔ M.atPair B l r) ∧
      (GameTreeProjects M π κ W l r ↔ ¬M.atPair B l r) :=
    ⟨(base _ _ lr rr).symm,(base' _ _ lr rr).symm⟩
  refine ⟨⟨q,S,q',S',U,W,pq,pq',rs,rs',ground,?_ ,fun E e cap' l r =>
    ⟨up E e cap' l r,up' E e cap' l r⟩⟩⟩
  intro E e conflict
  obtain ⟨l,r,_,_,t,w⟩ := conflict
  exact ordinal_game_nonoverlap_check grid typedU typedW
    (fun l r lr rr b => (ground _ _ lr rr).2.mp b.2 ((ground _ _ lr rr).1.mp b.1)) e _ _ ⟨t,w⟩

/-- On exactly the same fixed numeric programs and same old trees,
the actual δ-Lévy extension cannot have an overlap. Coverage is
equivalent to exclusion of the remaining literal numeric gap. -/
theorem separated_numeric_levy {π δ κ B : M.obj} (pair : SeparatedFrozenNumericPair M π κ B)
    (wd : Woodin M δ) (dk : M.mem δ κ) (hk : IU13B1.Large.Measurable M κ)
    {G : Set M.obj} (g : Generic (levyOrder M δ) G) :
    let E := extension (levyPresentation M δ) g
    let e := checkInclusion (levyPresentation M δ) g
    ¬NumericOverlap E (e.j π) (e.j (M.succ M.two)) (e.j pair.q) (e.j pair.S) (e.j pair.q') (e.j pair.S') ∧
      (MissingBranch E (e.j π) (e.j κ) (e.j pair.U) (e.j pair.W) ↔
        NumericGap E (e.j π) (e.j (M.succ M.two)) (e.j pair.q) (e.j pair.S) (e.j pair.q') (e.j pair.S')) := by
  let E := extension (levyPresentation M δ) g
  let e := checkInclusion (levyPresentation M δ) g
  have ec := (levy_retains_alphabet wd.1 dk hk g).2
  refine ⟨?_,?_⟩
  · rintro ⟨l,r,lr,rr,p,n⟩
    have q := pair.stable E e ec l r
    exact pair.disjoint E e ⟨l,r,lr,rr,q.1.mp p,q.2.mp n⟩
  exact exists_congr fun l => exists_congr fun r =>
    and_congr_right fun _ => and_congr_right fun _ =>
      let q := pair.stable E e ec l r
      and_congr (not_congr q.1.symm) (not_congr q.2.symm)

/-- Genuine typed, fixed-program no-overlap result for both original
binary games, in the very model in which the obstruction occurs. -/
theorem actual_binary_levy_no_overlap {V : ZFCModel.{0}} {P L T D : V.obj} {φ ψ : Formula}
    {G : Set V.obj} (sys : System V P L T D φ ψ)
    (N : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {δ κ : (extension N g).obj} (b : IU13B1.Sparse.NativeBinaryObstruction sys N g δ κ)
    (below : (extension N g).mem (extension N g).omegaTwo δ)
    (dk : (extension N g).mem δ κ) (hk : IU13B1.Large.Measurable (extension N g) κ) :
    let E := extension N g
    ∃ π R S, Grid E π ∧ Nonempty (SeparatedFrozenNumericPair E π κ R) ∧
      Nonempty (SeparatedFrozenNumericPair E π κ S) ∧ (¬won E R ∨ ¬won E S) := by
  obtain ⟨R,S,r,p,s,q,no⟩ := IU13B1.Sparse.actual_binary_obstruction_classes sys N g b
  obtain ⟨π,grid⟩ := Cross.grid_exists (extension N g)
  have cap := retained_ordinal_alphabet below dk hk
  exact ⟨π,R,S,grid,separated_frozen_numeric_pair grid cap r p,
    separated_frozen_numeric_pair grid cap s q,no⟩

end IU13B1.NativeProjection

