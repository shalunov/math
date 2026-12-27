import PrincipalBit824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824
open Indexed UnionCode Table Run
universe u
variable {M : Sets.{u}} (h : ZF M)

include h in
/-- One real codes the complete two-variable principal membership
relation for any coded Borel function. No uniform choice of programs
and no invariance of the function are needed. -/
theorem principal_borel {f : M.obj} (mf : codedMap M f) :
    ∃ p, code M p ∧ ∀ x r, real M x → real M r →
      (I M p x r ↔ tle M r (M.app f x)) := by
  obtain ⟨W,d⟩ := Word.mark_table h
  obtain ⟨q,cq,e⟩ := Principal.per_program h ((Word.allBasic_iff h f).mpr mf) d
  have all : RelIn M (fun _ _ => True) :=
    rel_by h _ (.eq 0 0) (fun _ => M.empty) (fun _ _ _ => iff_of_true rfl trivial)
  obtain ⟨p,cp,a⟩ := Word.anyOf h cq all
  refine ⟨p,cp,?_⟩
  intro x r rx rr
  change eval M p x r (zero h).val ↔ _
  rw [a _ _ rx rr]
  constructor
  · rintro ⟨i,_,s⟩
    obtain ⟨t,b,v⟩ := (e _ _ rx rr i).mp s
    obtain ⟨l,o,g,y,n⟩ := good b
    exact ⟨t.len,t.op,t.reg,t.yes,t.no,l,o,g,y,n,v⟩
  · rintro ⟨l,o,g,y,n,nl,mo,mg,my,mn,v⟩
    let t : Program M := ⟨l,o,g,y,n⟩
    obtain ⟨i,b⟩ := enumeration h (q := t) (Principal.working h d) ⟨nl,mo,mg,my,mn⟩
    exact ⟨i,trivial,(e _ _ rx rr i).mpr ⟨t,b,v⟩⟩

theorem ordinary_principal {f : M.obj} (mf : Word.allBasic h f) :
    ∃ q, Borel h q ∧ ∀ x r, real M x → real M r →
      (accepts (decode h q) x r (zero h) ↔ Abacus.computes M r (M.app f x)) := by
  obtain ⟨p,cp,d⟩ := principal_borel h ((Word.allBasic_iff h _).mp mf)
  obtain ⟨q,b,e⟩ := to_plain h cp
  exact ⟨q,b,fun x r rx rr => (e _ _ rx rr (zero h)).trans
    ((d x r rx rr).trans (Abacus.computes_iff h (Word.image mf.1 rx)).symm)⟩
end Brief824
