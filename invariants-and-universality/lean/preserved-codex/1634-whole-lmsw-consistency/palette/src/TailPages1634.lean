import TailBook1634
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

namespace Book
variable {D : Book V A}

theorem pages (D : Book V A) (e : Coded V P) (cc : Chain P V.omega)
    (s : ∀ p, P.valid p → V.mem p A) (g : Generic P G) (o : V.obj) (f : g.Domain) :
    ∃ l r, V.Map l V.omegaTwo V.omegaTwo ∧ V.Map r V.omegaTwo V.omegaTwo ∧
    ∀ x y, V.mem x V.omegaTwo → V.mem y V.omegaTwo →
      let W := D.sheet (V.ev l x) (V.ev r y)
      Safe P W ∧ ∀ n, V.mem n V.omega →
        (g.mem (inc g o (V.ordered (V.ordered x y) n)) f ↔ ∃ p ∈ G, V.atPair W n p) := by
  obtain ⟨C,_,v,_⟩ := id e
  obtain ⟨X,u⟩ := V.cartesian D.B V.omega
  obtain ⟨Y,y⟩ := V.cartesian X C
  obtain ⟨Z,z⟩ := V.cartesian V.omega C
  have w := inf_two V
  have t := sub_bound (inf_sub w)
  have c : Chain P V.omegaTwo := fun _ a => IU16410.ZFCModel.trans (cc _ a) t
  obtain ⟨H,_,sep,h⟩ := separated_table e g o f w c (product_low u w (square w D.prod) t) v y
  obtain ⟨R,d⟩ := V.defineRel D.B V.omegaTwo (fun i j =>
    ∀ t, V.mem t (V.ev D.J j) ↔ V.mem t Z ∧ V.atPair H (V.ordered i (π₀ V t)) (π₁ V t))
    (by cells1634)
  obtain ⟨L,l,m⟩ := select d (by
    intro i _
    obtain ⟨W,b⟩ := V.defineSet Z
      (fun t => V.atPair H (V.ordered i (π₀ V t)) (π₁ V t)) (by cells1634)
    have a : V.AtMost W V.omega := by
      apply anti_table cc (omegaInf V) (V.refl_bound _) v z (fun _ m => ((b _).mp m).1)
      intro t q ht hq ne
      obtain ⟨ht,k⟩ := (b _).mp ht
      obtain ⟨hq,j⟩ := (b _).mp hq
      obtain ⟨n,p,_,_,rfl⟩ := (z _).mp ht
      obtain ⟨n',p',_,_,rfl⟩ := (z _).mp hq
      simp only [Separated,π₀_pair,π₁_pair] at k j ⊢
      intro a
      subst n'
      have r := sep _ _ k j (fun e => ne (congrArg (V.ordered n) (ordered_inj (M:=V) e).2))
      simp only [Separated,π₀_pair,π₁_pair] at r
      exact r trivial
    obtain ⟨j,hj,k⟩ := D.pick W (by
      intro t ht
      obtain ⟨n,p,hn,hp,rfl⟩ := (z _).mp ((b _).mp ht).1
      exact ⟨_,_,hn,s _ ((v _).mp hp),rfl⟩) a
    exact ⟨_,hj,by rw [k];exact b⟩)
  obtain ⟨l₀,r₀,lm,rm,read⟩ := D.good.2 _ l
  refine ⟨_,_,lm,rm,?_⟩
  intro x y hx hy
  have a := pair_of D.prod hx hy
  dsimp only [sheet]
  rw [read _ _ hx hy]
  have key (n p) : V.atPair (V.ev D.J (val2 V L x y)) n p ↔
      V.mem (V.ordered n p) Z ∧ V.atPair H (V.ordered (V.ordered x y) n) p := by
    unfold val2 IU16410.Sets.atPair
    rw [ev_map l a,m _ a,π₀_pair,π₁_pair]
    exact Iff.rfl
  constructor
  · intro n p hp
    obtain ⟨_,_,_,b,r⟩ := (z _).mp ((key _ _).mp hp).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) r
    exact (v _).mp b
  intro n hn
  refine (h _ (pair_of u a hn)).trans ?_
  exact exists_congr fun p => and_congr_right fun hp =>
    ⟨fun t => (key _ _).mpr ⟨pair_of z hn ((v _).mpr (g.valid _ hp)),t⟩,
      fun t => ((key _ _).mp t).2⟩
end Book
end Tail
end
end IU1634.Native
