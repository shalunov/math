import IU4101RichChart
import IU4101ChartValid
import IU4102WordBijections
import IU4101FrozenAncestors
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU16410 IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103 IU4101ADRecoding IU4101FrozenAncestors
open IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative IU4101Fusion
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M K : Model.{u}}
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


def Listed (A : WiringData M) (a r t k : M.obj) : Prop :=
  ∃ l, l ∈ a ∧ ∃ n v : N M, IU4102.rel A.L l n.v r ∧ k = v.v ∧
    t = literalPrefix (IU823FO.val M t) (S n) ∧ Branch A l t n v

theorem listed_d (A : WiringData M) (a : M.obj)
    {Γ : Type u} {B : Ctx M Γ} {r t k : Γ → M.obj}
    (dr : V B r) (dt : V B t) (dk : V B k) :
    D B (fun x => Listed A a (r x) (t x) (k x)) := by
  apply D.ex
  let l := V.last B
  refine (l.mem (V.const a)).and ?_
  apply D.exN
  apply D.exN
  let n := Num.norm (V.last B.up).up
  let v := Num.norm (V.last B.up.up)
  exact (IU4101ClosedShapeCode.rel_code' (V.const A.L) l.up.up n.v dr.up.up.up).and
    ((dk.up.up.up.eq v.v).and
      ((dt.up.up.up.eq (IU4101ADBridge.literalPrefix_code (FnV.rd dt.up.up.up) n.s)).and
        (branch_d A l.up.up dt.up.up.up n v)))

def BookEntry (A : WiringData M) (a r z : M.obj) : Prop :=
  ∃ t k, z = M.ordered t k ∧ Listed A a r t k

theorem book_entry_d (A : WiringData M) (a : M.obj)
    {Γ : Type u} {B : Ctx M Γ} {r z : Γ → M.obj} (dr : V B r) (dz : V B z) :
    D B (fun x => BookEntry A a (r x) (z x)) := by
  apply D.ex
  apply D.ex
  let t := (V.last B).up
  let k := V.last B.up
  exact (dz.up.up.eq (t.ord k)).and (listed_d A a dr.up.up t k)

structure Book (A : WiringData M) (a W : M.obj) : Prop where
  graph : IU4102.fam W (IU4102.el a)
  entries : ∀ r e z, IU4102.val W r e → (z ∈ e ↔ BookEntry A a r z)

/-- The actual word tables can be recovered by separation from the
captured branch bit alone. All words are internal histories. -/
theorem book_exists (H : IU4102.ZF M.obj) (hw : IU4102.omega M.omega)
    (A : WiringData M) (a : M.obj) : ∃ W, Book A a W := by
  obtain ⟨X,xh⟩ := historyCarrier H hw
  obtain ⟨Y,bound⟩ := pairBound H X M.omega
  let row := fun r => IU311Internal.cut M Y (BookEntry A a r)
  have code : V (base M) row :=
    IU311Internal.vCut (p := fun r z => BookEntry A a r z) (V.const Y)
      (book_entry_d A a (V.root M).up (V.last _))
  obtain ⟨W,wg,read⟩ := graph_exact (P := fun _ => True) a code (fun _ _ => trivial)
  refine ⟨W,wg,?_⟩
  intro r e z re
  obtain ⟨_,rfl⟩ := (read r e).mp re
  refine (IU311Internal.mem_cut Y (book_entry_d A a (V.const r) (V.root M)) z).trans
    ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨t,k,rfl,_,_,n,v,_,rfl,eq,_⟩ := h
  have tm : maps t (S n).v M.omega := eq.symm ▸ IU4101ADBridge.literalPrefix_graph
    (IU823FO.val M t) (S n)
  exact bound t v.v _ ((xh t).mpr ⟨(S n).v,(S n).ok,tm⟩) v.ok
    ((pair_iff _ _ _).mpr rfl)

theorem Book.at {A : WiringData M} {a W r e t k : M.obj}
    (book : Book A a W) (re : IU4102.val W r e) :
    IU4102.val e t k ↔ Listed A a r t k := by
  refine (val_iff _ _ _).trans ((book.entries r e (M.ordered t k) re).trans ?_)
  constructor
  · rintro ⟨t',k',eq,h⟩
    obtain ⟨rfl,rfl⟩ := op_inj eq
    exact h
  · exact fun h => ⟨t,k,rfl,h⟩

theorem Book.row {A : WiringData M} {a W r e l : M.obj}
    (book : Book A a W) (space : SpacedLadders M.omega a A.L)
    (re : IU4102.val W r e) (la : l ∈ a) {n : N M} (nr : IU4102.rel A.L l n.v r)
    (t k : M.obj) :
    IU4102.val e t k ↔ maps t (S n).v M.omega ∧ ∃ v : N M, k = v.v ∧ Branch A l t n v := by
  rw [book.at re]
  constructor
  · rintro ⟨l',la',m,v,mr,kv,eq,b⟩
    obtain ⟨rfl,h⟩ := space.noOverlap l' l m.v n.v r la' la mr nr
    have mn := N.ext h
    subst m
    have tm : maps t (S n).v M.omega := eq.symm ▸ IU4101ADBridge.literalPrefix_graph
      (IU823FO.val M t) (S n)
    exact ⟨tm,v,kv,b⟩
  · rintro ⟨tm,v,kv,b⟩
    exact ⟨l,la,n,v,nr,kv,(history_round_trip (n := S n) tm).symm,b⟩

end IU4101Rich
