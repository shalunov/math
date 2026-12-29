import RR.ModelPile
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

variable {w l r : N M}

theorem tab_mono_eq (u : Inside a) (v : Inside b) (e : ∀ j, j < n → a j = b j) :
    tab n a = tab n b := by
  obtain ⟨h,rfl⟩ := u.repr
  obtain ⟨g,rfl⟩ := v.repr
  apply congrArg (cp n)
  apply D.ind (r:=fun i => i ≤ n → stack (val M h) i = stack (val M g) i) _ _ _ n (refl _)
  · unfold stack;fx
  · intro _
    have t (h : M.obj) : Step (fun i z => cp (val M h i) z) :=
      fun i z => (Num.val (V.const _) i).cp z
    rw [stack,stack,iter_zero _ (t h),iter_zero _ (t g)]
  intro i ih q
  rw [stack_s (fnVal M h),stack_s (fnVal M g),e i (Sle.mp q),ih (le_of_lt (Sle.mp q))]

def Box (n w z : N M) := z = tab n (look z) ∧ ∀ j, j < n → look z j < w

theorem boxD {v b t : Γ → N M} (a : Num A v) (c : Num A b) (d : Num A t) :
    D A (fun z => Box (v z) (b z) (t z)) := by
  let i := Num.norm (V.last A)
  apply D.and (d.eq (a.tab (r:=fun z => look (t z)) (d.up.look i)))
  apply D.allN
  exact (i.lt a.up).imp ((d.up.look i).lt c.up)

theorem look_in (z : N M) : Inside (look z) :=
  graph_exists ((Num.const _).look (Num.norm (V.root M)))

theorem box_tab (u : Inside f) (h : ∀ j, j < n → f j < w) : Box n w (tab n f) := by
  refine ⟨tab_mono_eq u (look_in _) (fun _ l => (look_tab u l).symm),fun j t => ?_⟩
  rw [look_tab u t]
  exact h j t

theorem Box.eq (a : Box n w l) (b : Box n w r)
    (e : ∀ j, j < n → look l j = look r j) : l = r :=
  (a.1.trans (tab_mono_eq (look_in l) (look_in r) e)).trans b.1.symm

def edit (n z i b : N M) := tab n (fun j => if j = i then b else look z j)

theorem editD {N' Z I B : Γ → N M} (a : Num A N') (d : Num A Z) (t : Num A I)
    (c : Num A B) : Num A (fun x => edit (N' x) (Z x) (I x) (B x)) :=
  Num.tab (r:=fun x j => if j = I x then B x else look (Z x) j) a
    (Num.cond ((Num.norm (V.last _)).eq t.up) c.up (d.up.look (Num.norm (V.last _))))

theorem edit_in (z i b : N M) : Inside (fun j => if j = i then b else look z j) :=
  graph_exists (Num.cond ((Num.norm (V.root M)).eq (Num.const i)) (Num.const b)
    ((Num.const z).look (Num.norm (V.root M))))

theorem edit_get (h : j < n) (z i b : N M) :
    look (edit n z i b) j = if j = i then b else look z j := look_tab (edit_in z i b) h

theorem edit_box (h : Box n w r) (v : l < w) (i : N M) : Box n w (edit n r i l) := by
  apply box_tab (edit_in _ _ _)
  intro j t
  split
  · exact v
  exact h.2 _ t

theorem edit_back (h : Box n w r) (l : N M) (i : N M) :
    edit n (edit n r i l) i (look r i) = r := by
  apply Eq.trans _ h.1.symm
  apply tab_mono_eq (edit_in _ _ _) (look_in _)
  intro j t
  rw [edit_get t]
  by_cases q : j = i
  · rw [q,ite_eq_left rfl]
  rw [ite_eq_right q,ite_eq_right q]

end Lottery

end Listing
end RR.Internal
