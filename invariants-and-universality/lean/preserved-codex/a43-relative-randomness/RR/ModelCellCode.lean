import RR.ModelParitySwap
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


def code (d x : N M) := tab d (look x) = x
def point (x : N M) := hi x = 0
def edge (x : N M) := hi x = 1

def fits (l x : N M) :=
  (∃ z, z ≤ l ∧ x = cp z 0) ∨ (∃ z, z < l ∧ x = cp z 1)

def cell (d l x : N M) := code d x ∧ ∀ i, i < d → fits l (look x i)
def limit (d l : N M) := S (tab d (fun _ => cp l 1))

theorem look_in (w : N M) : Inside (look w) := graph_exists (by fw)

theorem tab_le (u : Inside f) (v : Inside g) (a : ∀ i, i < d → f i ≤ g i) :
    tab d f ≤ tab d g := by
  have e : stack f d ≤ stack g d := by
    apply D.ind (r:=fun j => j ≤ d → stack f j ≤ stack g j) _ _ _ d (refl _)
    · obtain ⟨_,rfl⟩ := u.repr
      obtain ⟨_,rfl⟩ := v.repr
      unfold stack; fw
    · intro _
      have t {f : Fn M} (q : Inside f) : stack f 0 = 0 :=
        iter_zero _ (by intro Γ A i j x y; exact ((FnV.fixed q).call x).cp y)
      rw [t u,t v]
      exact refl _
    intro j ih l
    rw [stack_s u,stack_s v]
    exact cpMono (a _ (Sle.mp l)) (ih (ll (.inr (next _)) l))
  exact cpMono (refl _) e

theorem tab_eq (u : Inside f) (v : Inside g) (a : ∀ i, i < d → f i = g i) :
    tab d f = tab d g :=
  anti (tab_le u v (fun i h => .inl (a i h))) (tab_le v u (fun i h => .inl (a i h).symm))

theorem code_tab (d : N M) (u : Inside f) : code d (tab d f) :=
  tab_eq (look_in _) u (fun _ l => look_tab u l)

theorem code_eq (u : code d x) (v : code d y) (a : ∀ i, i < d → look x i = look y i) :
    x = y := u.symm.trans ((tab_eq (look_in _) (look_in _) a).trans v)

theorem cell_bound (u : cell d l x) : x < limit d l := by
  rw [limit,ltS,← u.1]
  apply tab_le (look_in _) (Rounding.const_in _)
  intro i v
  rcases u.2 i v with ⟨z,h,e⟩|⟨z,h,e⟩
  · rw [e]; exact cpMono h (zle _)
  rw [e]; exact cpMono (.inr h) (refl _)

theorem cellD (d l : N M) (v : Num A i) : D A (fun z => cell d l (i z)) := by
  have h := Num.tab (r:=fun z => look (i z)) (Num.const d)
    (v.up.look (Num.norm (V.last A)))
  apply D.and (h.eq v)
  unfold fits
  fw

def changeAt (d x i b : N M) := tab d (fun j => if j = i then b else look x j)

theorem replace_in (x i b : N M) : Inside (fun j => if j = i then b else look x j) :=
  graph_exists (by fw)

theorem change_cell (u : cell d l x) (v : fits l b) : cell d l (changeAt d x a b) := by
  refine ⟨code_tab d (replace_in _ _ _),fun i h => ?_⟩
  rw [changeAt,look_tab (replace_in _ _ _) h]
  split
  · exact v
  exact u.2 _ h

theorem at_same (v : a < d) (x b : N M) : look (changeAt d x a b) a = b := by
  rw [changeAt,look_tab (replace_in _ _ _) v,ite_eq_left rfl]

theorem away (v : a < d) (e : a ≠ b) (x y : N M) : look (changeAt d x b y) a = look x a := by
  rw [changeAt,look_tab (replace_in _ _ _) v,ite_eq_right e]

end RR.Internal.Cubical
