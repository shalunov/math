import FragTestBit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

namespace Bits
open Cross (numeral)
variable {n d m a' b' : Nat} {s u v : V.obj}

/-- A lookup by any function of the standard bits, including the low-bit
finite tables. This condition does not require the input coding to be injective. -/
def StandardBit (V : ZFCModel.{0}) (X s : V.obj) :=
  ∃ (code : V.obj → Nat → Bool) (read : (Nat → Bool) → Bool),
    (∀ x, V.mem x X → ∀ i, code x i = true ↔ V.mem (numeral V i) x) ∧
    ∀ x, V.mem x X → ∀ v, Out V V.omega X s V.one x v →
      (read (code x) = true ↔ V.mem V.empty v)

theorem obstruction (W : Stock V) (h : Nonstandard V b)
    (l : List Formula) (params : List V.obj) (c : Count V S) :
    ∃ k χ H A T f s, Universe V k χ H ∧ Candidate W H A T f l ∧
      V.sub S A ∧ (∀ x ∈ params, V.mem x A) ∧
      V.mem (V.ordered s V.empty) (V.app f W.Q) ∧ PairOK W s V.empty ∧
      Span V V.omega (C V) s (V.succ V.one) ∧ ¬StandardBit V (V.app f (C V)) s := by
  obtain ⟨s,p,w,bit⟩ := bit_stem W h.1
  obtain ⟨k,χ,H,A,T,f,h₀,u,r,t⟩ := candidate W l (V.ordered s V.empty :: params) c
  have m := (u.slice.d.stock W u.second).mpr
    ⟨(stock_pair _ _ _).mpr p,t _ (List.mem_cons_self ..)⟩
  have hs := (components u.slice.d.transitive (u.slice.d.transitive _
    (u.slice.d.maps.1.2 _ u.second).1 _ m)).1
  refine ⟨_,_,_,_,_,_,_,h₀,u,r,fun _ e => t _ (List.mem_cons_of_mem _ e),m,p,w,?_⟩
  obtain ⟨e,v,_,eq⟩ := collision u.slice h
  rintro ⟨code,read,ok,d⟩
  have sameCode : code V.empty = code (V.singleton b) := by
    funext j
    exact Bool.eq_iff_iff.mpr ((ok _ e j).trans
      ((eq (j+1) _ (lower V (Nat.lt_succ_self j))).trans (ok _ v j).symm))
  obtain ⟨j,a,y⟩ := w.1 V.one ((V.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨o,z,_⟩ := term_total y a V.empty
  obtain ⟨o',z',_⟩ := term_total y a (V.singleton b)
  have l₀ := (d _ e _ ((u.slice.out hs).mpr z)).trans (bit _ (.inl rfl) _ z)
  have l₁ := (d _ v _ ((u.slice.out hs).mpr z')).trans (bit _ (.inr rfl) _ z')
  rw [sameCode] at l₀
  exact V.laws.empty_spec _ (l₀.mp (l₁.mpr ((V.laws.pair_spec _ _ _).mpr (.inl rfl))))
end Bits

end IU13B2.Dyadic.Fragment
