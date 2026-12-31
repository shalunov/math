import MartinLR.Pad
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Signed
open Classical Computes
open FirstJump.Coding.Internal
open RR.Internal.Rounding
universe u
variable {M : Model.{u}} {x y z : Real M} {a b d e i j n q w k l m p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f g : Fn M} {H : N M → Real M → N M → Fn M}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
open FirstJump.Minima.Internal (Accessible accessSelf)
variable {s : Fn M} {R : N M → Real M}

theorem streamed (d : Accessible (bit x) R) :
    Accessible (bit x) (fun i => FirstJump.Coding.Internal.stream x (R i)) :=
  ((accessSelf x).weave d.even).weave d.odd

theorem read_block (h : Computes (bit x) s) (d : Accessible (bit x) R) :
    Computes (bit x) (fun i => readWord (rightTape (R (lo i))) (pos s (hi i)) (width s (hi i))) := by
  apply Computes.tab (r:=fun i j => bit (rightTape (R (lo i))) (plus (pos s (hi i)) j))
    (h.right.left.ap ident.right)
  apply (Computes.ap d.odd (ident.left.left.pair ((h.left.ap ident.left.right).add ident.right))).cong
  intro i
  rw [lo_cp,hi_cp]
  rfl

theorem mark_access (h : Computes (bit x) s) (d : Accessible (bit x) R) :
    Computes (bit x) (fun i => mark s x (R (lo i)) (hi i)) :=
  ((h.right.right.ap ident.right).look (read_block h d)).pair (streamed d)

theorem scanner (h : Computes (bit x) s) (d : Accessible (bit x) R) :
    Accessible (bit x) (fun i => v s x (R i)) := by
  let a := (mark_access h d).ap (ident.left.pair ident.right.left)
  apply ((Check.eq a ident.right.right).choose (kon 1) (kon 0)).cong
  intro i
  simp only [lo_cp,hi_cp,FirstJump.Coding.Internal.v,code_bit (mark_in h.1 _ _)]

theorem read (a : Clock s) (h : Computes (bit x) s) :
    Recovery.Reader x (v s x) := by
  refine ⟨fun d => scanner h d,fun i => ev (pos s i),h.left.add h.left,?_⟩
  intro i r t l
  exact limit_local a (fun _ _ => rfl) l

theorem reader_cone (a : Clock s) :
    OnCone (fun x => Recovery.Reader x (v s x) ∧ Field (fun r => (v s x r).v) ∧
      ∀ r, IU823FO.degree (join x r) = IU823FO.degree (v s x r)) := by
  obtain ⟨b,z⟩ := FirstJump.Coding.Internal.degree s a.inside
  refine ⟨join (code s) b,fun x u => ⟨read a (codeRead a.inside ((join_l _ _).trans u)),?_,
    fun r => (z x ((join_r _ _).trans u) r).symm⟩⟩
  apply FirstJump.Internal.Shifted.field_of_def
  exact fun t => vD (FnV.fixed a.inside) (RV.const x) t

end MartinLR.Signed
