import B2ReflectedWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

def recognizeCheck : Formula := sharpFEx (sharpFAnd (labelSlot 0 true)
    (sharpRename (push 3 (push 2 (push 4 (push 0 (fun _ => 5)))))
      (sharpForceSyntax (.eq 0 1))))

def recognitionParameters (M : Presentation O) (p z : V.obj) :=
  push M.carrier (push p (push M.edges (V.env z)))

theorem recognizeCheck.spec {p : V.obj} (v : O.valid p)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (zc : sharpLiteralConstructible V B x) (yc : sharpLiteralConstructible V B y) :
    sharpSat V B (push y (recognitionParameters M p x)) recognizeCheck ↔
      ∃ u, sharpLiteralConstructible V B u ∧ properLabel V B M.carrier y u true ∧
        sharpMarkedForces O B (push u (V.env x)) (.eq 0 1) p := by
  let w := push y (recognitionParameters M p x)
  have q : sharpLiteralConstructible V B p :=
    sharp_literal_constructible_transitive V B _ _ pc ((M.valid _).mpr v)
  have h : ∀ i, sharpLiteralConstructible V B (w i) :=
    inner_push (inner_push (inner_push (inner_push (w := V.env x) (fun _ => zc) lc) q) pc) yc
  unfold recognizeCheck
  rw [sharp_sat_exist]
  refine exists_congr fun u => and_congr_right fun uc => ?_
  rw [sharp_sat_and,labelSlot.iff _ _ h uc]
  apply and_congr Iff.rfl
  let r := push 3 (push 2 (push 4 (push 0 (fun _ => 5))))
  have a := sharp_class_rename V.mem (sharpLiteralConstructible V B)
    (sharpForceSyntax (.eq 0 1)) r (push u w)
  have e : push u w ∘ r = sharpForceFrame M p (push u (V.env x)) := by
    funext j
    rcases j with _|_|_|_|j <;> rfl
  rw [e] at a
  exact a.trans (sharp_sat_force_compile M pc lc _ _
    (inner_push (w := V.env x) (fun _ => zc) uc) p v)

theorem recognizeCheck.read {p : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (zc : sharpLiteralConstructible V B x) (yc : sharpLiteralConstructible V B y)
    (g : Generic O S) (m : S p) (a : sharpSat V B (push y (recognitionParameters M p x)) recognizeCheck) :
    check M g y = g.name x := by
  obtain ⟨u,uc,w,d⟩ := (recognizeCheck.spec (g.valid _ m) pc lc zc yc).mp a
  have l := (sharp_marked_actual_ordinary_truth M g pc lc (.eq 0 1) (push u (V.env x))
    (inner_push (w := V.env x) (fun _ => zc) uc)).mpr ⟨_,m,d⟩
  exact (properLabel.val (M := M) g w).symm.trans l

end IU13B2.Dyadic.InternalTree.Loom
