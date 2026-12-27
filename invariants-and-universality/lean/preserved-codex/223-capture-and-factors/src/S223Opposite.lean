import S223Local
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO

def opposite (z : Real M) := tape (fun i => bx (bit z i) 1)

theorem otherD {z : Γ → Real M} (h : RV A z) :
    RV A (fun t => opposite (z t)) := by
  apply FnV.tape
  unfold FnV
  exact (h.up.bit.call (Num.norm (V.last _))).bx (Num.const _)

theorem other_bit (z : Real M) (i : N M) :
    bit (opposite z) i = bx (bit z i) 1 := by
  have h := Computes.bx (TLe.refl z) (Computes.kon 1)
  rw [opposite,h.1.bit_tape]
  unfold bx
  split <;> simp [nz]

theorem other_degree (z : Real M) : degree (opposite z) = degree z := by
  apply (degree_eq _ _).mpr
  refine ⟨((TLe.refl z).bx (Computes.kon 1)).cong (fun i => (other_bit z i).symm),?_⟩
  apply ((TLe.refl (opposite z)).bx (Computes.kon 1)).cong
  intro i
  rw [other_bit,bxlaw,bit_bool]

theorem other_ae {P : Real M → Prop} (h : AE M P) : AE M (fun z => P (opposite z)) := by
  intro k
  obtain ⟨a,l,w,u,t,x,b,s,g⟩ := h k
  obtain ⟨y,e⟩ := seq_exists M (f:=fun j => (opposite (row M x j.v)).v)
    (by apply RV.v; apply otherD; unfold row; cp223)
  refine ⟨a,l,w,u,t,y,b,s,?_⟩
  intro r _ hr
  let F := fun _ : M.obj => opposite (row M r M.empty)
  have df : RV (base M) F := RV.const _
  have H : ¬P (row M (rowsOf M (single M M.empty) F) M.empty) := by
    rwa [row_rowsOf df (single_mem.mpr rfl)]
  obtain ⟨j,hj,d⟩ := g _ (rows_rowsOf df) H
  refine ⟨j,hj,fun m hm => ?_⟩
  have v := d m hm
  rw [row_rowsOf df ((s j hj).1 m hm)] at v
  unfold F at v
  rw [other_bit] at v
  have p : row M y j.v = opposite (row M x j.v) := by rw [row,e,view_eq]
  rw [single_mem.mp ((s j hj).1 m hm),p,other_bit,← v,bxlaw,bit_bool]

/-- A tag is a unary code for an arbitrary number of the model. -/
def tag (n : N M) := tape (fun i => if i < n then (1 : N M) else 0)

theorem tag_le (n : N M) (r : Real M) : TLe (tag n) r := by
  have a := (Computes.ident (o:=bit r)).iflt (Computes.kon n) (Computes.kon 1) (Computes.kon 0)
  apply a.cong
  intro i
  rw [tag,a.1.bit_tape]
  split <;> simp

def record (z : Real M) (i t : N M) := join (stripe z i) (tag t)

/-- The decoder receives two actual records. It has no access to the
input or the oracle being reconstructed. -/
theorem decode_pair {x y z : Real M} {i j t v : N M}
    (e : degree (stripe y i) = degree (stripe z j))
    (run : Evaluates (bit (join (record y i t) (record z j v))) H (bit x)) :
    TLe x (stripe y i) := by
  have l := ((degree_eq _ _).mp e).2
  exact ((degree_order_iff _ _).mpr ⟨H,run⟩).trans
    (join_le (join_le (TLe.refl _) (tag_le _ _)) (join_le l (tag_le _ _)))

end IU223FO.Slice
