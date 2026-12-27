import IU823PC
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}
variable {o a b c e : Fn M}

def cut (a b : N M) := iter a (fun _ k => pred k) b
theorem Num.cut (h : Num A i) (u : Num A j) : Num A (fun x => IU823FO.cut (i x) (j x)) :=
  Num.iter (s:=fun _ _ k => IU823FO.pred k) h u (by fd)
theorem Computes.cut (h : Computes o a) (u : Computes o b) :
    Computes o (fun i => IU823FO.cut (a i) (b i)) :=
  loop (s:=fun _ _ k => pred k) u h ident.right.right.prev

theorem psStep : Step (M:=M) (fun _ k => pred k) := fun _ h => h.pred
@[simp] theorem cut0 (a : N M) : cut a 0 = a := iter_zero _ psStep
theorem cuts (a b : N M) : cut a (S b) = pred (cut a b) := iter_succ _ psStep _
@[simp] theorem pred0 : pred (0 : N M) = 0 :=
  iter_zero (s:=fun i _ => i) _ (fun h _ => h)
@[simp] theorem zcut (a : N M) : cut 0 a = 0 := by
  apply D.ind (r:=fun x => cut 0 x = 0) _ (cut0 _) _ a
  · apply Num.eq; · apply Num.cut <;> fd
    fd
  · intro i h; rw [cuts,h,pred0]
@[simp] theorem cutss (a b : N M) : cut (S a) (S b) = cut a b := by
  apply D.ind (r:=fun x => cut (S a) (S x) = cut a x) _ _ _ b
  · apply Num.eq <;> apply Num.cut <;> fd
  · rw [cuts,cut0,pred_s,cut0]
  · intro i h; rw [cuts,h,cuts]
theorem cut_le (a b : N M) : cut a b = 0 ↔ a ≤ b := by
  apply D.ind (r:=fun x => ∀ y, cut y x = 0 ↔ y ≤ x) _ _ _ b a
  · repeat' first | with_reducible apply Num.cut | fo2
  · intro y; rw [cut0]; exact ⟨fun e => .inl e,fun h => anti h (zle _)⟩
  · intro i ih y
    rcases casesN y with rfl|⟨j,rfl⟩
    · exact iff_of_true (zcut _) (zle _)
    · rw [cutss,ih,Sle,ltS]

theorem cutstep {i n : N M} (h : i < n) : cut n i = S (cut (pred n) i) := by
  apply D.ind (r:=fun k => ∀ x, k < x → cut x k = S (cut (pred x) k)) _ _ _ i n h
  · repeat' first | with_reducible apply Num.cut | fo2
  · intro x e
    rcases casesN x with rfl|⟨y,rfl⟩
    · exact (lt0 _ e).elim
    · simp
  · intro j ih x e
    rcases casesN x with rfl|⟨y,rfl⟩
    · exact (lt0 _ e).elim
    · rw [cutss,pred_s,ih _ (ss.mp e)]
      rcases casesN y with rfl|⟨z,rfl⟩
      · exact (lt0 _ (ss.mp e)).elim
      · rw [pred_s,cutss]

theorem Computes.iflt (h : Computes o a) (u : Computes o b)
    (k : Computes o c) (l : Computes o e) :
    Computes o (fun i => if a i < b i then c i else e i) := by
  apply ((h.succ.cut u).ifz k l).cong
  intro i
  simp only [cut_le,Sle]

def bool (n : N M) : N M := if n = 0 then 0 else 1
def bx (a b : N M) : N M := if a = 0 then bool b else if b = 0 then 1 else 0
theorem nz : (1 : N M) ≠ 0 := sn _
@[simp] theorem b0 : bool (0 : N M) = 0 := ite_eq_left rfl
@[simp] theorem b1 : bool (1 : N M) = 1 := ite_eq_right nz
@[simp] theorem bb (i : N M) : bool (bool i) = bool i := by
  unfold bool; by_cases e : i = 0 <;> simp [e,nz]
theorem bxb (a b : N M) : bx (bool a) (bool b) = bx a b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [bx,bool,ha,hb,nz]
theorem bxc (a b : N M) : bx a b = bx b a := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [bx,bool,ha,hb]
theorem bxlaw (a b : N M) : bx (bx a b) b = bool a := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [bx,bool,ha,hb,nz]
theorem Computes.bool (h : Computes o a) : Computes o (fun i => IU823FO.bool (a i)) :=
  h.ifz (kon _) (kon _)
theorem Computes.bx (h : Computes o a) (u : Computes o b) :
    Computes o (fun i => IU823FO.bx (a i) (b i)) :=
  h.ifz u.bool (u.ifz (kon _) (kon _))

theorem Num.bool (h : Num A i) : Num A (fun a => IU823FO.bool (i a)) := by unfold IU823FO.bool; fd
theorem Num.bx (h : Num A i) (u : Num A j) :
    Num A (fun a => IU823FO.bx (i a) (j a)) := by unfold IU823FO.bx IU823FO.bool; fd

syntax "fo4" : tactic
macro_rules
  | `(tactic| fo4) => `(tactic| first
    | with_reducible apply Num.bool | with_reducible apply Num.bx
    | with_reducible apply Num.cut | with_reducible apply Num.iter | fo3)
macro "fx" : tactic => `(tactic| repeat' fo4)

theorem FnV.repr {x : Γ → Fn M} (d : FnV A x) :
    ∃ f : Γ → M.obj, V A f ∧ x = fun a => val M (f a) := ⟨_,d.graph,d.rep⟩
theorem Inside.repr (h : Inside a) : ∃ f, a = val M f := ⟨_,h.graph.fun_eq.symm⟩

end IU823FO
