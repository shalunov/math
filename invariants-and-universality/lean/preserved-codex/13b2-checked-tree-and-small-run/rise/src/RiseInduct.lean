import RisePrepare
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}


def Works (V : ZFCModel.{0}) (P L A a : V.obj) :=
  ∀ Q, Cut V P a Q → ∀ p, V.mem p Q → V.mem p A →
    ∃ q, V.atPair L q p ∧ Reading.Master V Q L A q

theorem blank (it : Iteration V P L T D₀) : V.mem V.empty P := by
  apply (it.conditions _).mpr
  have e (x) (h : V.mem x V.empty) := V.laws.empty_spec _ h
  exact ⟨⟨fun _ h => (e _ h).elim,fun _ _ _ h => (e _ h).elim,
    V.empty,fun _ h => (e _ h).elim,sub_bound (fun _ h => (e _ h).elim),
    by rintro _ ⟨_,h⟩; exact (e _ h).elim⟩,fun _ _ h => (e _ h).elim⟩

theorem blank_at (it : Iteration V P L T D₀) (c : Cut V P a Q) :
    V.mem V.empty Q :=
  (c _).mpr ⟨blank it,by rintro _ ⟨_,h⟩; exact (V.laws.empty_spec _ h).elim⟩

theorem null_unique (it : Iteration V P L T D₀) (c : Cut V P V.empty Q)
    (h : V.mem p Q) : p = V.empty := by
  obtain ⟨i,j⟩ := (c _).mp h
  apply V.laws.ext
  intro z
  refine ⟨?_,fun l => (V.laws.empty_spec _ l).elim⟩
  intro hz
  obtain ⟨x,v,rfl⟩ := ((it.conditions _).mp i).1.1 _ hz
  exact (V.laws.empty_spec _ (j x ⟨v,hz⟩)).elim

theorem base_works (it : Iteration V P L T D₀) (A : V.obj) : Works V P L A V.empty := by
  intro Q c p i j
  have r := Cross.cut_order it.orderOn c
  have eq (x) (m : V.mem x Q) : x = p := (null_unique it c m).trans (null_unique it c i).symm
  refine ⟨p,r.refl _ i,i,?_⟩
  intro D _ d q k _
  obtain rfl := eq q k
  obtain ⟨z,h,_⟩ := d.2 _ i
  have e := eq z (d.1 _ h)
  subst z
  exact ⟨_,j,h,_,i,r.refl _ i,r.refl _ i⟩

theorem progress (it : Iteration V P L T D₀) (k : Reading.ClosedPrefixes V A)
    (j : AllCuts V P L A) (ha : V.mem a A) (h : V.mem a V.omegaTwo)
    (old : Works V P L A a) : Works V P L A (V.succ a) := by
  intro R c p i m
  obtain ⟨Q,w⟩ := cut_exists V P a
  obtain ⟨x,l⟩ := prefix_exists V p a
  have v := prefix_condition it ((c _).mp i).1 (ord_mem V.laws.omegaTwo_spec.1.1 h) l
  obtain ⟨b,bx,e⟩ := old Q w x ((w _).mpr ⟨v,prefix_early l⟩) (k _ _ _ m ha l)
  obtain ⟨q,_,_,_,u,_,_,_,_,z⟩ := j a ha h Q R w c p x b i m l bx e
  exact ⟨_,u,z⟩

theorem omega_lt (V : ZFCModel.{0}) : V.mem V.omega V.omegaTwo :=
  V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ V.laws.omegaOne_spec.2.1

theorem finite_works (it : Iteration V P L T D₀) (k : Reading.ClosedPrefixes V A)
    (j : AllCuts V P L A) (u : V.sub V.omega A) :
    ∀ a, V.mem a V.omega → Works V P L A a := by
  have r (P L A a : Nat) : Uniform (fun M s => Works M (s P) (s L) (s A) (s a)) := by
    unfold Works
    repeat first | apply masterF | apply cutF | apply entryF | apply memF | apply toF | apply exF
                 | apply con | apply allF
  obtain ⟨_,w⟩ := r 1 2 3 0
  refine V.induct (push P (push L (V.env A))) (fun s => Works V (s 1) (s 2) (s 3) (s 0))
    ⟨_,w V⟩ (base_works it A) ?_
  exact fun _ h => progress it k j (u _ h) (V.laws.omegaTwo_spec.1.1.1 _ (omega_lt V) _ h)

end IU13B2.Dyadic.InternalTree.Rise
