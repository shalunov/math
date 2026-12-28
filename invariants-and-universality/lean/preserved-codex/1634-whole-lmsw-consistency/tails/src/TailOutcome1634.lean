import TailTransfer1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Tail
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)


theorem Book.lower {D : Book V A} (e : Coded V P) (cc : Chain P V.omega)
    (s : ∀ p, P.valid p → V.mem p A) (g : Generic P G) (h : o ∈ G)
    (z : (carrier e g o).ZFC) {Z D₀ : g.Domain}
    (u : D.Reads P g o e z Z D₀) :
    (carrier e g o).AtMost (inc g o V.omegaTwo) ((carrier e g o).power (inc g o V.omega)) := by
  let E := model e g o z
  obtain ⟨_,L,lm,read⟩ := u
  obtain ⟨H,r⟩ := V.defineRel D.B V.omega (fun t _ => π₀ V t = π₁ V t) (by cells1634)
  obtain ⟨l,r',a,b,p⟩ := D.pages e cc s g o (inc g o H)
  obtain ⟨f,fm,t⟩ := lift_label e g h z a lm
  have k (x y) (hx : V.mem x V.omegaTwo) (hy : V.mem y V.omegaTwo) :
      E.mem (inc g o V.empty)
        (val2 E D₀ (E.ev f (inc g o x)) (E.ev L (inc g o (V.ev r' y)))) ↔ x = y := by
    have w := p x y hx hy
    have hn := V.laws.infinity.1.1
    have v := read _ _ (ev_mem a hx) (ev_mem b hy) w.1 _ hn
    rw [t _ hx]
    refine (v.trans (w.2 _ hn).symm).trans ((inc_mem e g h _ _).trans ?_)
    refine (r.2 _ _ (pair_of D.prod hx hy) hn).trans ?_
    simp only [π₀_pair,π₁_pair]
  refine ⟨_,fm,?_⟩
  intro i j hi hj eq
  obtain ⟨x,hx,rfl⟩ := (inc_members g h V.omegaTwo _).mp hi
  obtain ⟨y,hy,rfl⟩ := (inc_members g h V.omegaTwo _).mp hj
  have ee : E.ev f (inc g o x) = E.ev f (inc g o y) := by
    rw [ev_map fm hi,ev_map fm hj]
    exact eq
  have v := (k _ _ hy hy).mpr rfl
  rw [←ee] at v
  exact congrArg (inc g o) ((k _ _ hx hy).mp v)

theorem Book.outcome {D : Book V A} (a : Base V T) (e : Coded V P) (cc : Chain P V.omega)
    (s : ∀ p, P.valid p → V.mem p A) (size : OrderSize P V.omegaTwo)
    (g : Generic P G) (h : o ∈ G)
    (z : (carrier e g o).ZFC) {Z D₀ : g.Domain}
    (v : (model e g o z).Product ((carrier e g o).power (inc g o V.omega))
      ((carrier e g o).power (inc g o V.omega)) Z) (u : D.Reads P g o e z Z D₀) :
    Syntax.LMSW.Arithmetic (carrier e g o) ∧
      Square (carrier e g o) ((carrier e g o).power (inc g o V.omega)) Z D₀ :=
  ⟨arithmetic a e cc size g h z (Book.lower e cc s g h z u),
   Book.transfer e cc s g h z (upper a e cc size g h z) v u⟩
end Tail
end
end IU1634.Native
