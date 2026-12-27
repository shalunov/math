import Degree824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {A B : M.obj}

/-- Keep the full stream of each code in the bank, addressed by (row,bit). -/
def bitBank (A : M.obj) : Lists M :=
  {bank h A with out := copies h (expand h M.empty).out}

theorem bitBank_stored (a : events M A) : stored (bitBank h A) := by
  obtain ⟨p,q,r,s,_⟩ := bank_stored h a
  exact ⟨p,q,r,s,copies_in h (Indexed.flip h (doubleTag h _ _))⟩

theorem bitBank_valid (a : events M A) : valid (bitBank h A) :=
  ⟨(bank_valid h a).1,copy_func h (fun _ => ⟨_,rfl,fun _ e => e⟩)⟩

theorem bitBank_value (a : events M A) {c : Context M} {U : c.B.obj}
    (e : reads (bitBank h A) c U) (i k : O M) :
    output (bitBank h A) (valAt c U) (pair h i k) ↔ atCode (M.app A i.val) c k := by
  have cp := a.2 i.val i.property
  obtain ⟨E,_,r⟩ := readCode h cp
  obtain ⟨V,v,q⟩ := partition h c U i
  have b : bitGraph A i = Arc M E := funext fun x => funext fun y => propext (r x y)
  have t : reads (expand h E) c V := by
    refine ⟨v,?_⟩
    rw [q]
    intro j
    dsimp only
    rw [e.2]
    simp only [bitBank,bank,any_comp,any_group,any_copy,b]
    have f (P : O M → Prop) : any (Principal.snd h) P (pair h i j) ↔ P j := by
      simp only [any,Principal.snd_eq,exists_eq_left]
    rw [f,f]
    rfl
  have o := graph_reads h cp r c V t k
  rw [q] at o
  exact (any_copy h (expand h M.empty).out (valAt c U) i k).trans o

theorem event_matrix (a : events M A) :
    coded (matrix h (fun c i => atCode (M.app A i.val) c)) := by
  refine ⟨_,bitBank_stored h a,bitBank_valid h a,?_⟩
  intro c U e j
  obtain ⟨i,k,rfl⟩ := decompose h j
  rw [mat_ok]
  exact bitBank_value h a e i k

end Brief824.Degree
