import IU13BDigitChart

namespace IU13B1.Digit
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}

theorem word (M : ZFCModel.{0}) (R : M.obj) : ∃ w, real M w ∧ Chart M w R := by
  obtain ⟨u,s,h⟩ := spin M
  obtain ⟨w,r⟩ := M.cut M.omega (push u (M.env R))
    (fun t => ∃ p, M.atPair (t 1) (t 0) p ∧ M.mem p (t 2)) (by int16410)
  change ∀ n, M.mem n w ↔ M.mem n M.omega ∧ ∃ p, M.atPair u n p ∧ M.mem p R at r
  obtain ⟨v,c⟩ := M.relate M.omega (M.sUnion (M.sUnion u)) (M.env u)
    (fun t => M.atPair (t 2) (t 0) (t 1)) (by int16410)
  change M.Rel _ _ v (M.atPair u) at c
  have k (n p) : M.atPair v n p ↔ M.mem n M.omega ∧ M.atPair u n p := by
    constructor
    · intro l
      obtain ⟨i,j,a,b,e⟩ := c.1 _ l
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact ⟨a,(c.2 _ _ a b).mp l⟩
    exact fun ⟨a,b⟩ => (c.2 _ _ a (second_bound b)).mpr b
  obtain ⟨p,l,a⟩ := s.1
  refine ⟨w,(M.laws.power_spec _ _).mpr (fun _ i => ((r _).mp i).1),M.empty,v,rfl,
    ⟨⟨p,l,(k _ _).mpr ⟨M.laws.infinity.1.1,a⟩⟩,?_⟩,?_⟩
  · intro n z j
    obtain ⟨hn,m⟩ := (k _ _).mp j
    obtain ⟨i,y,_,q,f,rfl,g,b⟩ := s.2 _ _ m
    exact ⟨i,y,_,q,f,rfl,g,(k _ _).mpr ⟨M.laws.infinity.1.2 _ hn,b⟩⟩
  intro n z e
  obtain ⟨hn,m⟩ := (k _ _).mp e
  refine ⟨?_,fun i => (r _).mpr ⟨hn,z,m,i⟩⟩
  intro i
  obtain ⟨_,t,y,b⟩ := (r _).mp i
  exact h _ _ _ y m ▸ b

theorem coincide (c : Chart M w R) (d : Chart M w S)
    (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    M.atPair R i j ↔ M.atPair S i j := by
  obtain ⟨_,u,rfl,a,f⟩ := c
  obtain ⟨_,v,rfl,b,g⟩ := d
  obtain ⟨n,_,⟨_,rfl,p⟩,⟨_,rfl,q⟩⟩ := cover a b hi hj
  exact ⟨fun r => (g _ _ q).1 ((f _ _ p).2 r),fun s => (f _ _ p).1 ((g _ _ q).2 s)⟩

end IU13B1.Digit
