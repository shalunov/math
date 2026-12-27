import IU863Search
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
variable {o a b d e f g : Fn M}
def reg (p : N M) := lo (hi (pred (lo p)))
def sub (p code : N M) := cp (S code) p
def addr (p i x y : N M) := cp 0 (cp p (cp i (cp x y)))
def Raw (P : N M → Prop) (p i x y : N M) := P (addr p i x y)
def Read (P : N M → Prop) (p x y : N M) := Raw P p (reg p) x y

def Op (P : N M → Prop) (p x y w r : N M) :=
  let b := hi r
  (lo r = 0 ∧ Read P (hi p) x y) ∨
  (lo r = 1 ∧ y = x) ∨
  (lo r = (S 1) ∧ y = b) ∨
  (lo r = (S (S 1)) ∧ Raw P p b x w ∧ y = S w) ∨
  (lo r = (S (S (S 1))) ∧ Raw P p b x w ∧ y = lo w) ∨
  (lo r = (S (S (S (S 1)))) ∧ Raw P p b x w ∧ y = hi w) ∨
  (lo r = (S (S (S (S (S 1))))) ∧ Raw P p b (cp x y) 0 ∧
      ∀ t, t < y → Raw P p b (cp x t) (look w t) ∧ look w t ≠ 0) ∨
  (lo r = (S (S (S (S (S (S 1)))))) ∧ Raw P p (hi b) x w ∧ Raw P p (lo b) w y) ∨
  (lo r = (S (S (S (S (S (S (S 1))))))) ∧ Raw P p (lo b) x (lo w) ∧ Raw P p (hi b) x (hi w) ∧ y = cp (lo w) (hi w)) ∨
  (lo r = (S (S (S (S (S (S (S (S 1)))))))) ∧ Raw P p (lo b) (lo x) (look w 0) ∧ y = look w (hi x) ∧
      ∀ t, t < hi x → Raw P p (hi b) (cp (lo x) (cp t (look w t))) (look w (S t))) ∨
  (lo r = (S (S (S (S (S (S (S (S (S 1))))))))) ∧ Raw P p (lo b) x w ∧
      ((w = 0 ∧ Raw P p (lo (hi b)) x y) ∨ (w ≠ 0 ∧ Raw P p (hi (hi b)) x y)))

def Fire (o : Fn M) (P : N M → Prop) (p i x y w : N M) :=
  (lo p = 0 ∧ o (plus (ev x) (hi p)) = y) ∨
    (lo p ≠ 0 ∧ Op P p x y w (codeAt (pred (lo p)) i))

def Engine (o : Fn M) (P : N M → Prop) (z w : N M) :=
  Fire o P (lo z) (lo (hi z)) (lo (hi (hi z))) (hi (hi (hi z))) w

def Universal (o : Fn M) (P : N M → Prop) :=
  ∀ p i x y, Raw P p i x y ↔ ∃ w, Fire o P p i x y w

syntax "ucalc" : tactic
macro_rules
  | `(tactic| ucalc) => `(tactic| first
    | with_reducible apply Pos.and | with_reducible apply Pos.or
    | with_reducible apply Pos.all | with_reducible apply Pos.eq
    | with_reducible apply Pos.ne | with_reducible apply Pos.lt
    | with_reducible apply Pos.fact
    | with_reducible apply Computes.ident | with_reducible apply Computes.kon
    | assumption
    | with_reducible apply Computes.left | with_reducible apply Computes.right
    | with_reducible apply Computes.prev | with_reducible apply Computes.succ
    | with_reducible apply Computes.pair | with_reducible apply Computes.add
    | with_reducible apply Computes.look | with_reducible apply code_comp)

theorem op_pos (hd : Computes o a) (he : Computes o b) (hf : Computes o d)
    (hg : Computes o e) (hh : Computes o f) :
    Pos o (fun P i => Op P (a i) (b i) (d i) (e i) (f i)) := by
  unfold Op Read Raw reg addr
  have b' := hd.ap Computes.ident.left
  have c' := hg.ap Computes.ident.left
  have d' := hh.ap Computes.ident.left
  have e' := he.ap Computes.ident.left
  repeat' first
    | ucalc
    | exact b' | exact c' | exact d' | exact e'

theorem fire_pos (c : Inside o) (hd : Computes o a) (he : Computes o b) (hf : Computes o d)
    (hg : Computes o e) (hh : Computes o f) :
    Pos o (fun P i => Fire o P (a i) (b i) (d i) (e i) (f i)) :=
  ((Pos.eq hd.left (.kon _)).and
    (Pos.eq ((Computes.self c).ap ((hf.add hf).add hd.right)) hg)).or
      ((Pos.ne hd.left (.kon _)).and (op_pos hd hf hg hh (code_comp hd.left.prev he)))

theorem engine_pos (c : Inside o) (hd : Computes o a) (he : Computes o b) :
    Pos o (fun P i => Engine o P (a i) (b i)) :=
  fire_pos c hd.left hd.right.left hd.right.right.left hd.right.right.right he

end Search

end IU863.Labels
end
