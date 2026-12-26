import IU4102RankedArguments
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def ClosedRankName (a z I r n : V) : Prop :=
  (r = a ∧ n = z) ∨ (r ∈ a ∧ ∃ k, val I r k ∧ succ k n)

def closedRankNameF (a z I r n : Nat) : F :=
  alt (both (.eq r a) (.eq n z)) <|
    both (.mem r a) (ex (both (valF (I+1) (r+1) 0) (succF 0 (n+1))))

theorem closedRankNameS (s : Nat → V) (a z I r n : Nat) :
    sat (closedRankNameF a z I r n) s ↔ ClosedRankName (s a) (s z) (s I) (s r) (s n) := by
  simp only [closedRankNameF,ClosedRankName,orS,andS,sat,exS,valS,succS,push]

/-- Countability of the actual height in its model gives literal
natural names of all earlier ranks together with the top rank.
The top has reserved name zero, and previous names shift by
one internally. No stronger countability hypothesis is added. -/
theorem actualClosedOrdinalNames (H : ZF V) {w a z : V}
    (hw : omega w) (zw : z ∈ w) (zz : void z) (cnt : emb (el a) (el w)) :
    emb (fun r => le r a) (el w) := by
  obtain ⟨I,gI,injI⟩ := cnt
  obtain ⟨b,sb⟩ := adjunction H a a
  have ntype (r n : V) (h : ClosedRankName a z I r n) : n ∈ w := by
    rcases h with ⟨_,e⟩|⟨_,k,ik,kn⟩
    · exact e.symm ▸ zw
    · obtain ⟨n',n'w,kn'⟩ := hw.1.2 k (typed gI ik).2
      exact (succEq H kn' kn) ▸ n'w
  obtain ⟨J,gJ,eJ⟩ := makeGraph H ⟨b,sb⟩ (ClosedRankName a z I)
    (ex (both (pairF 1 2 0) (closedRankNameF 3 4 5 2 0)))
    (push a (push z fun _ => I)) (by intros; simp only [exS,andS,pairS,closedRankNameS,push])
    (fun r n _ h => ntype r n h) (by
      intro r ra
      rcases ra with ra|ra
      · obtain ⟨k,rk⟩ := total gI ra
        obtain ⟨n,_,kn⟩ := hw.1.2 k (typed gI rk).2
        refine ⟨n,fun u => ⟨?_,fun e => .inr ⟨ra,k,rk,e.symm ▸ kn⟩⟩⟩
        rintro (⟨e,_⟩|⟨_,k',rk',kn'⟩)
        · exact (noSelfMem H a (e ▸ ra)).elim
        · have e := unique gI rk' rk
          subst k'
          exact succEq H kn' kn
      · subst r
        exact ⟨z,fun u => ⟨fun e => e.elim And.right (fun e' => (noSelfMem H a e'.1).elim),
          fun e => .inl ⟨rfl,e⟩⟩⟩)
  refine ⟨J,gJ,?_⟩
  intro r s n rn sn
  rcases ((eJ r n).mp rn).2 with ⟨ra,nz⟩|⟨_,k,rk,kn⟩ <;>
    rcases ((eJ s n).mp sn).2 with ⟨sa,nz'⟩|⟨_,l,sl,ln⟩
  · exact ra.trans sa.symm
  · exact (zz l (nz ▸ succMem ln)).elim
  · exact (zz k (nz' ▸ succMem kn)).elim
  · have e := succUniq H ln kn
    subst l
    exact injI r s k rk sl

end IU4102.Native
