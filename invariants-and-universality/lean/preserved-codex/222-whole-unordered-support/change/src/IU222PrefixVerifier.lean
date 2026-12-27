import IU222PressureCut
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


open IU225.PackedProgram IU225.FiniteCert
set_option maxHeartbeats 16000000
variable {o : Fn M} {G : M.obj} {U : N M → Real M → N M} {r s : Real M}
    {B a z y c i j l b v : N M}

theorem bit_word (u i : N M) : bit (unword u) i = bool (look u i) := by
  have d : Inside (look u) := graph_exists ((Num.const _).look (Num.norm (V.root M)))
  exact d.bit_tape _

theorem tests_exists {b : Fn M} {p : N M → N M → Prop}
    (h : Tests o (fun x => p (lo x) (hi x))) (k : Computes o b) :
    Tests o (fun i => ∃ j, j < b i ∧ p i j) := by
  apply (Tests.allBelow (p:=fun i j => ¬p i j) h.not k).not.congr
  intro i
  constructor
  · intro e
    obtain ⟨j,v⟩ := not_forall.mp e
    exact ⟨j,byContradiction (fun b => v fun l => (b l).elim),
      byContradiction fun b => v fun _ => b⟩
  rintro ⟨j,l,a⟩ u
  exact u j l a

theorem word_program {w i : Fn M} (u : Computes o w) (h : Computes o i) :
    Computes o (fun t => bit (unword (w t)) (i t)) :=
  (u.look h).bool.cong fun _ => (bit_word _ _).symm

theorem pref_rule {w a r k i y u : Fn M} (p : Computes o w)
    (h : Computes o a) (z : Computes o r) (j : Computes o k)
    (l : Computes o i) (b : Computes o y) (v : Computes o u) :
    Tests o (fun t => Rule (bit (unword (w t))) (r t) (a t) (k t) (i t) (y t) (u t)) := by
  have oracle := word_program p l
  unfold Rule
  cs

theorem pref_checks {w c i y u : Fn M} (p : Computes o w) (a : Computes o c)
    (d : Computes o i) (b : Computes o y) (v : Computes o u) :
    Tests o (fun t => Checks (bit (unword (w t))) (c t) (i t) (y t) (u t)) := by
  unfold Checks outputOf lengthOf
  apply Tests.and
  · cs
  apply Tests.and
  · cs
  unfold Valid
  apply Tests.allBelow
  · apply Tests.imp
    · cs
    apply Tests.and
    · unfold lengthOf; cs
    exact pref_rule (p.ap Computes.ident.left) (v.ap Computes.ident.left)
      (computes_instruction (a.ap Computes.ident.left) Computes.ident.right.left)
      Computes.ident.right.left Computes.ident.right.right
      ((v.ap Computes.ident.left).look Computes.ident.right).left.prev
      ((v.ap Computes.ident.left).look Computes.ident.right).right
  cs

theorem pref_dispatch {w q : Fn M} (p : Computes o w) (a : Computes o q) :
    Computes o (fun t => dispatch (unword (w t)) (q t)) := by
  let b := a.left.look a.right.left
  apply b.right.look
  apply Computes.tab (r:=fun t => bit (join (unword (w t)) (tag (hi (hi (q t)))))) b.left
  have v := (compDiv o).ap Computes.ident.right
  apply (v.right.ifz (word_program (p.ap Computes.ident.left) v.left)
    (v.left.iflt (a.right.right.ap Computes.ident.left) (Computes.kon 1) (Computes.kon 0))).cong
  intro t
  rcases parity (hi t) with ⟨i,e|e⟩
  · simp only [e,div_even,hi_cp,lo_cp,ite_true]
    exact (join_spec _ _ i).1.symm
  simp only [e,div_odd,hi_cp,lo_cp,ite_eq_right nz]
  exact (tag_bit _ _).symm.trans (join_spec _ _ i).2.symm

end IU222FO.Decode
