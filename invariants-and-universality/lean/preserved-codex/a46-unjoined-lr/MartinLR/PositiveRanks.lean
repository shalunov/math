import MartinLR.OrderReports
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Above AboveJump Cofinal Shared cone_cofinal)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {F : Real M → M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

namespace Weighted
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
variable {x B r : Real M} {G : Fn M}

/-- The positive-index sum of the manuscript, with an explicit zero
summand at the empty prefix. Each stage s has denominator 2^s. -/
def positiveTerm (x r : Real M) (G : Fn M) (s n : N M) :=
  if n = 0 then 0 else cost (universal x) r G s n

def PositiveRanked (x B r : Real M) :=
  ∃ G : Fn M, Computes (bit B) G ∧ (∀ n, 0 < n → Ordering n (G n)) ∧
    ∃ C, ∀ h s, sigma h (positiveTerm x r G s) ≤ stretch C s

theorem positiveTerm_in (u : Inside G) (x r : Real M) (s : N M) :
    Inside (positiveTerm x r G s) := by
  let i := Num.norm (V.root M)
  exact graph_exists (Num.cond (i.eq (Num.const 0)) (Num.const 0)
    ((FnV.fixed ((uniPC x).costIn u r s)).call i))

/-- The unweighted level zero can be put back using its unique order.
The extra cost is at most the mass of the universal semimeasure. -/
theorem positive_iff : PositiveRanked x B r ↔ Ranked x B r := by
  constructor
  · rintro ⟨G,g,o,C,v⟩
    let a := orderCode (universal x) 0
    let H := fun n => if n = 0 then a else G n
    have u : Computes (bit B) H := ident.ifz (kon a) g
    have y (n) : Ordering n (H n) := by
      by_cases e : n = 0
      · subst n
        rw [show H 0 = a from ite_eq_left rfl]
        exact (uniPC x).ordering 0
      rw [show H n = G n from ite_eq_right e]
      exact o _ ((zle _).resolve_left (Ne.symm e))
    refine ⟨H,u,y,plus C 1,fun h s => ?_⟩
    let J := fun n => universal x n s
    have j : Inside J := graph_exists ((uniPC x).atD (Num.norm (V.root M)) (Num.const _))
    have l := positiveTerm_in g.1 x r s
    rw [stretch_add]
    apply ll _ (sum_mono (v h s) ((uni_semi x).bound h s))
    rw [←sigma_add l j]
    apply sigma_mono ((uniPC x).costIn u.1 r s) (inside_add l j)
    intro n _
    by_cases e : n = 0
    · subst n
      have b := ((y 0).1 (Cyl r 0) ⟨r,rfl⟩).2
      have t : look (H 0) (Cyl r 0) = pow 0 :=
        anti b (by rw [pow,stretch_zero]; exact ((y 0).1 _ ⟨r,rfl⟩).1)
      rw [cost,t,power_left,stretch_zero]
      exact leQ _ _
    rw [positiveTerm,ite_eq_right e,cost,cost,show H n = G n from ite_eq_right e]
    exact leP _ _
  rintro ⟨G,g,o,C,v⟩
  refine ⟨G,g,fun n _ => o n,C,fun h s => ?_⟩
  apply ll _ (v h s)
  apply sigma_mono (positiveTerm_in g.1 x r s) ((uniPC x).costIn g.1 r s)
  intro n _
  by_cases e : n = 0
  · rw [positiveTerm,ite_eq_left e]
    exact zle _
  rw [positiveTerm,ite_eq_right e]
  exact refl _

end Weighted
end MartinLR
