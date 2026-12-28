import TailPages1634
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


def ReadsBits (V : ZFCModel.{0}) (B X D : V.obj) :=
  ∀ f, ∃ l r, V.Map l V.omegaTwo X ∧ V.Map r V.omegaTwo X ∧
    ∀ x y, V.mem x V.omegaTwo → V.mem y V.omegaTwo → ∀ n, V.mem n V.omega →
      (V.atPair f (V.ordered x y) n ↔ V.mem n (val2 V D (V.ev l x) (V.ev r y))) ∧
      V.mem (V.ordered x y) B

theorem square_of_bits (s : V.AtMost (V.power V.omega) V.omegaTwo)
    (z : V.Product (V.power V.omega) (V.power V.omega) Z)
    (dm : V.Map d Z (V.power V.omega)) (why : ReadsBits V B (V.power V.omega) d) :
    Square V.toSets (V.power V.omega) Z d := by
  let X := V.power V.omega
  obtain ⟨I,J,m,j⟩ := inverse s
  refine ⟨dm,?_⟩
  intro H hm
  obtain ⟨f,r⟩ := V.defineRel B V.omega
    (fun t n => V.mem n (val2 V H (V.ev J (π₀ V t)) (V.ev J (π₁ V t)))) (by cells1634)
  obtain ⟨l,g,lm,gm,w⟩ := why f
  have pack (L) (u : V.Map L V.omegaTwo X) :
      ∃ p, V.Map p X X ∧ ∀ x, V.mem x X → V.app p x = V.ev L (V.ev I x) := by
    obtain ⟨p,pm,e⟩ := V.func X X (fun x => V.ev L (V.ev I x))
      (by cells1634) (fun _ hx => ev_mem u (ev_mem m hx))
    exact ⟨_,pm,fun _ hx => (ev_map pm hx).symm.trans (e _ hx)⟩
  obtain ⟨p,pm,a⟩ := pack _ lm
  obtain ⟨q,qm,b⟩ := pack _ gm
  refine ⟨_,_,pm,qm,?_⟩
  intro x y hx hy
  have i := ev_mem m hx
  have k := ev_mem m hy
  have l₀ := pair_of z hx hy
  have r₀ := pair_of z (ev_mem lm i) (ev_mem gm k)
  rw [a _ hx,b _ hy,←ev_map hm l₀,←ev_map dm r₀]
  apply V.laws.ext
  intro n
  by_cases hn : V.mem n V.omega
  · obtain ⟨v,u⟩ := w _ _ i k _ hn
    simp only [r.2 _ _ u hn,π₀_pair,π₁_pair,j _ hx,j _ hy] at v
    exact v
  exact iff_of_false (fun h => hn ((V.laws.power_spec _ _).mp (ev_mem hm l₀) _ h))
    (fun h => hn ((V.laws.power_spec _ _).mp (ev_mem dm r₀) _ h))

theorem checked_ev (e : Coded V P) (g : Generic P G) (h : o ∈ G)
    (z : (carrier e g o).ZFC) (fm : V.Map f A B) (hx : V.mem x A) :
    (model e g o z).ev (inc g o f) (inc g o x) = inc g o (V.ev f x) := by
  obtain ⟨m,t⟩ := inc_map e g h fm
  rw [ev_map (M:=model e g o z) m (show (model e g o z).mem (inc g o x) (inc g o A) from (inc_mem e g h _ _).mpr hx),ev_map fm hx]
  exact t _ hx

theorem lift_label (e : Coded V P) (g : Generic P G) (h : o ∈ G)
    (z : (carrier e g o).ZFC) {L : g.Domain} (fm : V.Map f V.omegaTwo V.omegaTwo)
    (lm : (model e g o z).Map L (inc g o V.omegaTwo) ((model e g o z).power (inc g o V.omega))) :
    let E := model e g o z
    ∃ p, E.Map p E.omegaTwo (E.power E.omega) ∧ ∀ x, V.mem x V.omegaTwo →
      E.ev p (inc g o x) = E.ev L (inc g o (V.ev f x)) := by
  let E := model e g o z
  obtain ⟨p,m,c⟩ := E.func E.omegaTwo (E.power E.omega)
    (fun x => E.ev L (E.ev (inc g o f) x)) (by cells1634)
    (fun _ hx => ev_mem (M:=E) lm (ev_mem (M:=E) (inc_map e g h fm).1 hx))
  refine ⟨_,m,?_⟩
  intro x hx
  rw [c (inc g o x) ((inc_mem e g h _ _).mpr hx),checked_ev e g h z fm hx]
end Tail
end
end IU1634.Native
