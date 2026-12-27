import ClassZF16410
/-! Interpreting the original Sets signature on L. The remaining
ZFC fields are isolated for the actual interpretation, not postulated. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel
variable {M : ZFCModel.{0}}

open Classical in
def appL (M : ZFCModel.{0}) (f x : Obj M) : Obj M :=
  if h : InL M (M.app f.val x.val) then ⟨_,h⟩ else emptyL M

def inner (M : ZFCModel.{0}) (a b k : Obj M) : Sets.{0} where
  obj := Obj M
  mem := mem M
  empty := emptyL M
  pair := pairL M
  sUnion := unionL M
  power := powerL M
  app := appL M
  omega := omegaL M
  omegaOne := a
  omegaTwo := b
  K := k

theorem inner_application (a b k : Obj M) :
    ∀ f x y, (inner M a b k).atPair f x y →
      (∀ z, (inner M a b k).atPair f x z → z=y) → (inner M a b k).app f x=y := by
  intro f x y h q
  change Obj M at f x y
  have mem_val (z) (u : M.atPair f.val x.val z) : InL M z := by
    have w := inL_down f.2 u
    have p : M.mem (M.pair x.val z) (M.ordered x.val z) :=
      (M.laws.pair_spec _ _ _).mpr (.inr rfl)
    exact inL_down (inL_down w p) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  have e : M.app f.val x.val=y.val := M.laws.application _ _ _ h
    (fun z w => congrArg (fun t : Obj M => t.val) (q ⟨z,mem_val z w⟩ w))
  change appL M f x=y
  have p : InL M (M.app f.val x.val) := e.symm ▸ y.2
  rw [appL,dite_eq_left p]; exact Subtype.ext e

theorem inner_ZFC_iff (a b k : Obj M) :
    let V := inner M a b k
    V.ZFC ↔ (∀ X, ∃ i, V.Ordinal i ∧ V.Equinum X i) ∧
      V.Next V.omega a ∧ V.Next a b ∧ V.IsAleph a k := by
  constructor
  · exact fun h => ⟨h.choice,h.omegaOne_spec,h.omegaTwo_spec,h.K_spec⟩
  rintro ⟨c,u,v,w⟩
  exact ⟨obj_ext,fun _ => M.laws.empty_spec _,obj_pair,obj_union,obj_power,obj_infinity M,
    obj_foundation,obj_separation,obj_replacement,inner_application a b k,c,u,v,w⟩

theorem inner_ord (a b k x : Obj M) :
    (inner M a b k).Ordinal x ↔ M.Ordinal x.val := by
  have tr (y : Obj M) : (inner M a b k).isTrans y ↔ M.isTrans y.val := by
    constructor
    · intro h i m j t
      have z := inL_down y.2 m
      exact h ⟨i,z⟩ m ⟨j,inL_down z t⟩ t
    exact fun h i m j t => h _ m _ t
  constructor
  · rintro ⟨e,f,g⟩
    refine ⟨(tr _).mp e,fun y m => (tr ⟨y,inL_down x.2 m⟩).mp (f _ m),fun i j u v => ?_⟩
    exact Or.imp (fun h => congrArg (fun t : Obj M => t.val) h) id
      (g ⟨i,inL_down x.2 u⟩ ⟨j,inL_down x.2 v⟩ u v)
  rintro ⟨e,f,g⟩
  exact ⟨(tr _).mpr e,fun y m => (tr y).mpr (f _ m),
    fun i j u v => Or.imp Subtype.ext id (g _ _ u v)⟩
end IU16410.Construct
