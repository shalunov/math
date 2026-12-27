import IU823Finite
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

variable {o t a b c : Fn M}
theorem Computes.trans (h : Computes o t) (g : Computes t a) : Computes o a := by
  refine ⟨g.1,fun W hw => g.2 W ?_⟩
  intro u hu inst
  rcases inst with rfl|k
  · exact h.2 W hw
  · exact hw _ hu (.inr k)
theorem Computes.self (h : Inside o) : Computes o o :=
  ⟨h,fun _ w => w _ h (.inl rfl)⟩
theorem derives (h : Inside t)
    (k : ∀ W, Closed o W → Instruction o W t) : Computes o t :=
  ⟨h,fun _ w => w _ h (k _ w)⟩

namespace Computes
theorem cong (h : Computes o a) (e : ∀ i, a i = b i) : Computes o b := funext e ▸ h
theorem ident : Computes o (fun i => i) :=
  derives (graph_exists (by fg)) (fun _ _ => .inr (.inl rfl))
theorem kon (x : N M) : Computes o (fun _ => x) :=
  derives (graph_exists (by fg)) (fun _ _ => .inr (.inr (.inl ⟨x,rfl⟩)))
theorem succ (h : Computes o a) : Computes o (fun i => S (a i)) :=
  derives (graph_exists (by rw [← h.1.graph.fun_eq]; fg))
    fun _ w => .inr (.inr (.inr (.inl ⟨_,h.2 _ w,.inl rfl⟩)))
theorem left (h : Computes o a) : Computes o (fun i => lo (a i)) :=
  derives (graph_exists (by rw [← h.1.graph.fun_eq]; fg))
    fun _ w => .inr (.inr (.inr (.inl ⟨_,h.2 _ w,.inr (.inl rfl)⟩)))
theorem right (h : Computes o a) : Computes o (fun i => hi (a i)) :=
  derives (graph_exists (by rw [← h.1.graph.fun_eq]; fg))
    fun _ w => .inr (.inr (.inr (.inl ⟨_,h.2 _ w,.inr (.inr (.inl rfl))⟩)))

theorem ap (h : Computes o a) (k : Computes o b) : Computes o (fun i => a (b i)) :=
  derives (graph_exists (by rw [← h.1.graph.fun_eq,← k.1.graph.fun_eq]; fg))
    fun _ w => .inr (.inr (.inr (.inr (.inl ⟨_,_,h.2 _ w,k.2 _ w,.inl rfl⟩))))
theorem pair (h : Computes o a) (k : Computes o b) : Computes o (fun i => cp (a i) (b i)) :=
  derives (graph_exists (by rw [← h.1.graph.fun_eq,← k.1.graph.fun_eq]; fg))
    fun _ w => .inr (.inr (.inr (.inr (.inl ⟨_,_,h.2 _ w,k.2 _ w,.inr (.inl rfl)⟩))))
theorem ifz (h : Computes o a) (k : Computes o b) (l : Computes o c) :
    Computes o (fun i => if a i = 0 then b i else c i) :=
  derives (graph_exists (by rw [← h.1.graph.fun_eq,← k.1.graph.fun_eq,← l.1.graph.fun_eq]; fg))
    fun _ w => .inr (.inr (.inr (.inr (.inr ⟨_,_,_,h.2 _ w,k.2 _ w,l.2 _ w,rfl⟩))))
theorem prim (h : Computes o a) (k : Computes o b) :
    Computes o (fun i => iter (a (lo i)) (fun j l => b (cp (lo i) (cp j l))) (hi i)) := by
  apply derives
  · apply graph_exists
    rw [← h.1.graph.fun_eq,← k.1.graph.fun_eq]
    apply Num.iter <;> fg
  exact fun _ w => .inr (.inr (.inr (.inr (.inl ⟨_,_,h.2 _ w,k.2 _ w,.inr (.inr rfl)⟩))))

theorem loop {s : N M → N M → N M → N M}
    (h : Computes o a) (k : Computes o b)
    (u : Computes o (fun i => s (lo i) (lo (hi i)) (hi (hi i)))) :
    Computes o (fun i => iter (b i) (s i) (a i)) := by
  apply ((k.prim u).ap (ident.pair h)).cong
  intro i
  simp only [lo_cp,hi_cp]

theorem add (h : Computes o a) (k : Computes o b) :
    Computes o (fun i => plus (a i) (b i)) :=
  loop (s:=fun _ _ z => S z) k h ident.right.right.succ
theorem prev (h : Computes o a) :
    Computes o (fun i => pred (a i)) :=
  loop (s:=fun _ j _ => j) h (kon _) ident.right.left

theorem search (h : Computes o a)
    (e : ∀ i, a (cp i (b i)) = 0 ∧ ∀ j, j < b i → a (cp i j) ≠ 0) :
    Computes o b := by
  apply derives
  · let r := fun i j => a (cp i j) = 0 ∧ ∀ k, k < j → a (cp i k) ≠ 0
    have d : ∀ i, pick 0 (r i) = b i := by
      intro i
      apply pick_spec (p:=r i) (e i)
      intro j h
      exact anti ((total _ _).resolve_right fun z => h.2 _ z (e i).1)
        ((total _ _).resolve_right fun z => (e i).2 _ z h.1)
    rw [show b = (fun i => pick 0 (r i)) from (funext d).symm]
    apply graph_exists
    apply Num.pick
    unfold r
    rw [← h.1.graph.fun_eq]
    fg
  exact fun _ w => .inr (.inr (.inr (.inl ⟨_,h.2 _ w,.inr (.inr (.inr e))⟩)))
end Computes
end IU823FO
