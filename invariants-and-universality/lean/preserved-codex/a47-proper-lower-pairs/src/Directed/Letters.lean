import Directed.Addresses
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

/-- All cyclic equality questions use the reserved addresses in the
old decoder. At the otherwise unused rows the same bank stores the
whole main digit, or the auxiliary pair number. -/
def question (π x : Fn M) (k : N M) :=
  let r := row k
  let p := hi (lo k)
  if hi k = 0 then
    if hi r ≤ 1 then
      if π (cp r (x (cell r (lo p)))) = hi p then 1 else 0
    else if data (lo r) (x (lo r)) = p then 1 else 0
  else phase (x k)

def name (π x : Fn M) := tape (question π x)

theorem question_bool (π x : Fn M) (k : N M) :
    IU823FO.bool (question π x k) = question π x k := by
  simp only [question]
  split
  · split <;> split <;> simp
  exact phase_bool _

theorem questionPC (v : Computes o π) (a : Computes o x₀) (b : Computes o f) :
    Computes o (fun n => question π x₀ (f n)) := by
  let r := b.left.left
  let p := b.left.right
  let h := a.ap r.left
  let d := r.left.right.ifz h (((compDiv o).ap h).left)
  let z := v.ap (r.pair (a.ap ((r.pair p.left).pair (kon 0))))
  exact b.right.ifz ((Check.le r.right (kon 1)).choose
    ((Check.eq z p.right).choose (kon 1) (kon 0))
    ((Check.eq d p).choose (kon 1) (kon 0))) (((compDiv o).ap (a.ap b)).right)

theorem question_inside (v : Effective π) (a : Inside x₀) : Inside (question π x₀) :=
  (questionPC (v x₀) (Computes.self a) ident).1

theorem name_bit (v : Effective π) (a : Inside x₀) (k : N M) :
    bit (name π x₀) k = question π x₀ k := by
  rw [name,(question_inside v a).bit_tape,question_bool]

theorem namePC (v : Effective π) (a : Computes o x₀) : Computes o (bit (name π x₀)) :=
  (questionPC (v o) a ident).cong fun k => (name_bit v a.1 k).symm

theorem question_local (π x y : Fn M) (k : N M) (h : ∀ i, i ≤ k → x i = y i) :
    question π x k = question π y k := by
  simp only [question]
  split
  · rename_i e
    have w : cell (row k) (lo (hi (lo k))) ≤ k := by
      apply ll (cp_mono_left (cp_mono_right (lo_le (hi (lo k))) (row k)) 0)
      rw [show cp (cp (row k) (hi (lo k))) 0 = k from saved_cell k e]
      exact refl _
    rw [h _ w,h _ (ll (lo_le _) (row_le k))]
  rw [h _ (refl _)]

theorem question_cell (π x : Fn M) (h : hi r ≤ 1) (l z) :
    question π x (cell r (cp l z)) = if π (cp r (x (cell r l))) = z then 1 else 0 := by
  simp only [question,row,cell,lo_cp,hi_cp,ite_true,ite_eq_left h]
  split <;> simp_all

theorem question_saved (π x : Fn M) (k z) :
    question π x (bank k z) = if data k (x k) = z then 1 else 0 := by
  have a : ¬S (1 : N M) ≤ 1 := fun w => nlt w (next _)
  simp only [question,row,cell,bank,lo_cp,hi_cp,ite_true,ite_eq_right a]

theorem cyclic_at (v : Effective π) (a : Inside x₀) (h : hi r ≤ 1) (l) :
    At (cyclic (name π x₀) r) l (π (cp r (x₀ (cell r l)))) := by
  intro k
  rw [cyclic_bit,sampleBit,name_bit v a,←show cell r (cp l k) = cp (cp r (cp l k)) 0 from rfl,
    question_cell π x₀ h]
  split
  · rename_i e;exact iff_of_true rfl e.symm
  rename_i e
  exact iff_of_false (Ne.symm nz) (Ne.symm e)

end Product

end Directed
