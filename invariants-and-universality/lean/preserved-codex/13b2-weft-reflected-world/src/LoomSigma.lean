import LoomTotal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax

def Algebraic (V : ZFCModel.{0}) (o c W S : V.obj) :=
  V.sub S W ∧ (∀ B, V.sub B c → (∀ x, V.mem x B → ∃ k, V.mem k o ∧
    ∀ y, V.mem y c → MatchesWord V x y k → V.mem y B) → V.mem B S) ∧
  (∀ A B, V.mem A S → (∀ x, V.mem x B ↔ V.mem x c ∧ ¬ V.mem x A) → V.mem B S) ∧
  (∀ A B F, V.mem A S → V.mem B S → (∀ x, V.mem x F ↔ V.mem x A ∧ V.mem x B) → V.mem F S) ∧
  ∀ F U, V.Map F o W → (∀ i B, V.mem i o → V.atPair F i B → V.mem B S) →
    (∀ x, V.mem x U ↔ ∃ i B, V.mem i o ∧ V.atPair F i B ∧ V.mem x B) → V.mem U S

theorem algebra_iff : Algebraic V V.omega (C V) (V.power (C V)) S ↔ SigmaC V S := by
  constructor
  · rintro ⟨h,j,k,l,u⟩
    refine ⟨h,fun _ o => j _ o.1 o.2,k,l,?_⟩
    intro F A a b
    apply u _ _ a.1
    · intro i x m d
      exact (map_at a.1 d) ▸ a.2 _ m
    intro x
    rw [b]
    exact ⟨fun ⟨_,m,v⟩ => ⟨_,_,m,(a.1.2 _ m).2,v⟩,
      fun ⟨_,_,m,d,v⟩ => ⟨_,m,(map_at a.1 d).symm ▸ v⟩⟩
  rintro ⟨h,j,k,l,u⟩
  refine ⟨h,fun _ b c => j _ ⟨b,c⟩,k,l,?_⟩
  intro F A m a b
  apply u _ _ ⟨m,fun _ x => a _ _ x (m.2 _ x).2⟩
  intro x
  rw [b]
  exact ⟨fun ⟨_,_,i,v,t⟩ => ⟨_,i,(map_at m v).symm ▸ t⟩,fun ⟨_,i,v⟩ => ⟨_,_,i,(m.2 _ i).2,v⟩⟩

theorem algebra_def (V : ZFCModel.{0}) (o c W S : Nat) :
    V.D (fun s => Algebraic V (s o) (s c) (s W) (s S)) := by
  obtain ⟨_,p⟩ := (show Uniform (fun M s => Algebraic M (s o) (s c) (s W) (s S)) by
    unfold Algebraic MatchesWord
    repeat first | apply graph_mapF | apply SyntaxAll.entryF | apply subF | apply memF | apply con | apply notF | apply toF | apply SyntaxAll.cond | apply allF | apply exF)
  exact ⟨_,p V⟩

theorem digit_induction (h : Ranked V L) (m : V.Map f (C V) (C V))
    (step : ∀ i, V.mem i V.omega →
      (∀ j, V.mem j V.omega → V.atPair L i j → Event V (fun t => V.mem j (V.app f t))) →
      Event V (fun t => V.mem i (V.app f t))) : BorelDigits V f := by
  obtain ⟨B,b⟩ := V.cut V.omega (push V.omega (push (C V) (push (V.power (C V)) (V.env f))))
    (fun s => ¬∃ A, V.sub A (s 2) ∧ (∀ S, Algebraic V (s 1) (s 2) (s 3) S → V.mem A S) ∧
      ∀ x, V.mem x (s 2) → (V.mem x A ↔ ∃ u, V.atPair (s 4) x u ∧ V.mem (s 0) u))
    (by repeat first | apply algebra_def | apply D.sub | apply D.atom | apply D.atPair | apply D.iff | apply D.neg | apply D.imp | apply D.every | apply D.both | apply D.some)
  have e (i) : V.mem i B ↔ V.mem i V.omega ∧ ¬ Event V (fun t => V.mem i (V.app f t)) := by
    apply (b i).trans
    refine and_congr_right fun _ => not_congr (exists_congr fun A => ?_)
    unfold BorelC
    dsimp only [push,env]
    simp only [algebra_iff,and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun _ =>
      imp_congr_right fun l => iff_congr Iff.rfl
        ⟨fun ⟨_,u,v⟩ => (map_at m u).symm ▸ v,fun v => ⟨_,(m.2 _ l).2,v⟩⟩
  refine ⟨m,fun i l => Classical.byContradiction fun n => ?_⟩
  obtain ⟨x,u,v⟩ := h B (fun _ k => ((e _).mp k).1) ⟨_,(e _).mpr ⟨l,n⟩⟩
  have a := (e _).mp u
  exact a.2 (step _ a.1 fun _ l j => Classical.byContradiction fun z => v _ j ((e _).mpr ⟨l,z⟩))

end IU13B2.Dyadic.InternalTree.Loom
