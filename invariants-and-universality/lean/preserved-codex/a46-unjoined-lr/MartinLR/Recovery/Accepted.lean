import MartinLR.Recovery.UpperRow
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {I J K : Γ → N M} {C : Γ → Real M}

open FirstJump.Coding.Internal (Later finite_later Binary)
variable {o R R' u' r' s' y' : Real M} {e g m : N M} {R₀ T Y : Γ → Real M}

open FirstJump
variable {β C₀ τ μ : Real M → Real M}

variable {E : Real M} {Φ : Real M → M.obj} {A₀ : AddressOrder M} {H : Real M → Prop}
variable {φ : Real M → Real M}
open FirstJump.Majorants.Internal (Event liveD)
open FirstJump.Coding.Internal (v Clock)

def Accepted (E : Real M) (β C₀ : Real M → Real M) (a : Fn M)
    (x z b : Real M) (i n k m l : N M) (R t : Real M) :=
  let v := reply m l R
  lo v = 1 ∧ lo (hi v) = k ∧ Passed E β C₀ a x z b i n (hi v) R t

theorem acceptedD (d : ProjectionData Φ A₀ H E i φ β C₀ τ μ) (q : Clock a)
    (x z b : Real M) (n k m l : N M) (R : RV A R₀) (s : RV A T) :
    D A (fun j => Accepted E β C₀ a x z b i n k m l (R₀ j) (T j)) := by
  let w := (Num.const l).look (cylD (evenD R) (Num.const m))
  exact (w.lo.eq (Num.const _)).and ((w.hi.lo.eq (Num.const _)).and
    (passedD d q x z b n w.hi R s))

theorem true_row (d : ProjectionData Φ A₀ H E i φ β C₀ τ μ)
    (h : Shift R (join (μ (Coding.Internal.v a x R)) (join z b)))
    (u : Finite.Implements (join o R) e (bit r))
    (v : MartinLof y (μ (Coding.Internal.v a x R)))
    (p : ProjectedRow (β (Coding.Internal.v a x R)) (C₀ (Coding.Internal.v a x R))
      (μ (Coding.Internal.v a x R)) (evenPart (μ (Coding.Internal.v a x R))) r (lo i)
      (conditioned (hi i) t))
    (f : Probe o e (lo (lo i)) n k m l (join R (conditioned (hi i) t))) :
    Accepted E β C₀ a x z b i n k m l R t := by
  obtain ⟨w,q,b₁,c⟩ := probe_all f
  have a₁ : lo (reply m l R) = 1 ∧ hi (reply m l R) = w := accept_iff.mp q
  simp only [Accepted,a₁.2]
  refine ⟨a₁.1,b₁,fun y t₁ => ?_⟩
  apply (conditional_ae w (p.2 n).2.1).mono
  intro s l₀
  rw [←shift_identify h v t₁]
  apply (d.exact_event _ p).mpr
  apply l₀
  apply (signal_spec u _ _ _ _).mpr
  exact ⟨k,c _ ((sample_mem w).transfer (conditioned_prefix w s))⟩

theorem good_trial (d : ProjectionData Φ A₀ H E i φ β C₀ τ μ)
    (p : Success a β C₀ τ μ i x (join z b) o e R) (n k m l : N M) :
    Thin (fun t => ¬(Probe o e (lo (lo i)) n k m l (join R (conditioned (hi i) t)) →
      Accepted E β C₀ a x z b i n k m l R t)) (FirstJump.Internal.Shifted.six M) := by
  obtain ⟨h,_,u,_,v,r⟩ := p
  exact (near_bad r).sub fun _ x y => x (true_row d h u v y)

end Triangle
end MartinLR.Recovery
