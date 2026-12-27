import CrossBank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

open IU11121.Forcing.Syntax
variable {S : IU11121.Forcing.Order M.toSets} (B : Presentation S) {N E v r : M.obj}

def children (M : ZFCModel.{0}) (N : M.obj) := M.sUnion (M.sUnion N)

theorem child_mem (b : M.atPair N v r) : M.mem v (children M N) :=
  (M.laws.union_spec _ _).mpr ⟨_,(M.laws.union_spec _ _).mpr ⟨_,b,
    (M.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

def edgeExpr (M : ZFCModel.{0}) (E v u : M.obj) := push E (push v (M.env u))
def entryF : Formula := entry 0 1 2

theorem definable_entry (M : ZFCModel.{0}) (l e i j p : ℕ) :
    M.D (fun f => Interpret M (f l) (edgeExpr M (f e) (f i) (f j)) entryF (f p)) := by
  apply (dInterpret M entryF l p (fun | 0 => e | 1 => i | _ => j)).congr
  intro f
  have eq : (fun k => f ((fun | 0 => e | 1 => i | _ => j) k)) =
      edgeExpr M (f e) (f i) (f j) := by
    funext k
    cases k with
    | zero => rfl
    | succ k => cases k <;> rfl
  rw [eq]

structure LocalTables (B : Presentation S) (a N E T D : M.obj) : Prop where
  valid : ∀ p v, S.valid p → (M.atPair T p (M.ordered a v) ↔
    M.mem v (children M N) ∧ Forces S (push v (M.env N)) (.mem 0 1) p)
  comparison : ∀ p v u, S.valid p → (M.atPair D p (M.ordered a (M.ordered v u)) ↔
    M.mem v (children M N) ∧ M.mem u (children M N) ∧ Forces S (edgeExpr M E v u) entryF p)
  carrier : ∀ p z, M.atPair T p z → S.valid p ∧ ∃ v, z = M.ordered a v
  edges : ∀ p z, M.atPair D p z → S.valid p ∧ ∃ v u, z = M.ordered a (M.ordered v u)

theorem coord_domain (M : ZFCModel.{0}) (a X : M.obj) :
    ∃ W, ∀ z, M.mem z W ↔ ∃ v, M.mem v X ∧ z = M.ordered a v := by
  obtain ⟨W,d⟩ := M.cartesian (M.singleton a) X
  refine ⟨W,?_⟩
  intro z
  rw [d]
  constructor
  · rintro ⟨i,v,hi,hv,rfl⟩
    have eq := ((M.laws.pair_spec _ _ _).mp hi).elim id id
    exact ⟨_,hv,by rw [eq]⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),hv,rfl⟩

end IU13B2.Dyadic.Cross
