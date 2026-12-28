import FragRules
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

def Region (V : ZFCModel.{0}) (H S : V.obj) :=
  ∀ A, V.mem A S ↔ V.sub A H ∧ Count V A

theorem region (V : ZFCModel.{0}) (H : V.obj) : ∃ S, Region V H S := by
  obtain ⟨S,h⟩ := V.cut (V.power H) (V.env V.omega)
    (fun t => V.AtMost (t 0) (t 1)) (by sets16410)
  exact ⟨S,fun _ => (h _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)⟩

theorem expand_map (r : Region V H S) (h : Rule V H f) :
    ∃ g, V.Map g S S ∧ ∀ X, V.mem X S → Step V H f X (V.app g X) := by
  obtain ⟨b,d⟩ := V.relate S S (push H (V.env f))
    (fun e => Step V (e 2) (e 3) (e 0) (e 1)) (by
      unfold Step
      have aux (a i j k : Nat) : V.D (fun e => V.atPair (e a) (V.ordered (e i) (e j)) (e k)) := by
        have t : V.D (fun e => ∃ z, z = V.ordered (e i) (e j) ∧ V.atPair (e a) z (e k)) := by
          int16410
        exact t.congr (fun e => ⟨fun ⟨_,rfl,l⟩ => l,fun l => ⟨_,rfl,l⟩⟩)
      repeat first | apply aux | apply D.sub | apply D.atom | apply D.imp | apply D.every |
        apply D.both)
  change V.Rel S S b (Step V H f) at d
  apply select d
  intro A hA
  obtain ⟨sub,c⟩ := (r _).mp hA
  obtain ⟨B,t,m,p⟩ := enlarge h sub c
  exact ⟨_,(r _).mpr ⟨t,m⟩,p⟩

structure ChainRows (V : ZFCModel.{0}) (H f A u : V.obj) : Prop where
  start : V.app u V.empty = A
  rows : ∃ S, V.Map u V.omega S
  inside : ∀ n, V.mem n V.omega → V.sub (V.app u n) H
  small : ∀ n, V.mem n V.omega → Count V (V.app u n)
  next : ∀ n, V.mem n V.omega → Step V H f (V.app u n) (V.app u (V.succ n))

theorem sequence (h : Rule V H f) (sub : V.sub A H) (c : Count V A) :
    ∃ u, ChainRows V H f A u := by
  obtain ⟨S,r⟩ := region V H
  obtain ⟨g,m,l⟩ := expand_map r h
  obtain ⟨u,v,t⟩ := V.iterate m ((r _).mpr ⟨sub,c⟩)
  refine ⟨u,map_at v t.1,⟨_,v⟩,fun _ n => ((r _).mp (v.2 _ n).1).1,
    fun _ n => ((r _).mp (v.2 _ n).1).2,?_⟩
  intro n hn
  rw [V.run_eval m v t _ hn]
  exact l _ (v.2 _ hn).1

theorem ChainRows.increasing (w : ChainRows V H f A g)
    (hi : V.mem i V.omega) (hj : V.mem j V.omega) (h : V.mem i j) :
    V.sub (V.app g i) (V.app g j) := by
  obtain ⟨_,m⟩ := w.rows
  have aux : ∀ n, V.mem n V.omega → ∀ a b, V.atPair g i a → V.atPair g n b →
      V.mem i n → V.sub a b := by
    refine V.induct (push g (V.env i))
      (fun e => ∀ a b, V.atPair (e 1) (e 2) a → V.atPair (e 1) (e 0) b →
        V.mem (e 2) (e 0) → V.sub a b) (by int16410) ?_ ?_
    · exact fun _ _ _ _ l => (V.laws.empty_spec _ l).elim
    intro n hn prev a b u v t
    have eq : V.app g (V.succ n) = b := map_at m v
    subst b
    apply fun x hx => (w.next n hn).1 x ?_
    rcases (V.mem_succ _ _).mp t with k|k
    · exact prev a _ u (m.2 _ hn).2 k x hx
    have e : V.app g i = a := map_at m u
    subst a
    exact (show i = n from k) ▸ hx
  exact aux j hj _ _ (m.2 _ hi).2 (m.2 _ hj).2 h

end IU13B2.Dyadic.Fragment
