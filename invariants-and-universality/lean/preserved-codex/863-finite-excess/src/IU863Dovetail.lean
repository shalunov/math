import IU863Ballot
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Search
open Vote
variable {P Q : N M → Prop} {p b n q i j T m h : N M} {r s : Real M} {o a d : Fn M}

def unpack (h T m : N M) (P : N M → Prop) (z w : N M) :=
  Ballot h T m P (lo z) (lo (hi z)) (lo (hi (hi z))) (lo (hi (hi (hi z))))
    (lo (hi (hi (hi (hi z))))) (hi (hi (hi (hi (hi z))))) w

theorem unpack_pos (o : Fn M) (h T m : N M) :
    Pos o (fun P i => unpack h T m P (lo i) (hi i)) := by
  unfold unpack Ballot Poll Read Raw addr reg Next Say tally send sub ev
  repeat' first | ucalc | with_reducible apply Computes.bx | with_reducible apply canon_comp

def Rules (o : Fn M) (h T m : N M) (P : N M → Prop) (z : N M) :=
  (lo (lo z) = 0 ∧ Engine o P (hi (lo z)) (hi z)) ∨
  (lo (lo z) = 1 ∧ unpack h T m P (hi (lo z)) (hi z))

theorem rules_pos (d : Inside o) (h T m : N M) : Pos o (Rules o h T m) := by
  have t := (unpack_pos o h T m).pull (Computes.ident.left.right.pair Computes.ident.right)
  simp only [lo_cp,hi_cp] at t
  exact ((Pos.eq Computes.ident.left.left (.kon 0)).and
    (engine_pos d Computes.ident.left.right Computes.ident.right)).or
    ((Pos.eq Computes.ident.left.left (.kon 1)).and t)

def Complete (h T m : N M) (P : N M → Prop) :=
  ∀ p q i j n b, Say P p q i j n b ↔ ∃ w, Ballot h T m P p q i j n b w

def Answers (o : Fn M) (h T m : N M) := Pos.Provable (Rules o h T m)

theorem answer_forms (d : Inside o) (h T m : N M) : LocalPred M (Answers o h T m) :=
  fun _ => (rules_pos d h T m).endForm (by assumption)

theorem answer_machine (d : Inside o) (h T m : N M) :
    Universal o (Answers o h T m) := by
  intro p i x y
  rw [Raw,Answers,(rules_pos d h T m).unfold]
  simp only [Rules,addr,Engine,lo_cp,hi_cp,Ne.symm nz,false_and,true_and,or_false]

theorem answer_complete (d : Inside o) (h T m : N M) :
    Complete h T m (Answers o h T m) := by
  intro p q i j n b
  rw [Say,Answers,(rules_pos d h T m).unfold]
  simp only [Rules,tally,unpack,lo_cp,hi_cp,nz,false_and,true_and,false_or]

end Search

end IU863.Labels
end
