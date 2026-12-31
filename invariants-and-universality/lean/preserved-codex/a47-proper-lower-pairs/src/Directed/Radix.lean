import Directed.Intervals
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

def totalWords (g : Arithmetic M) (n : N M) := count (Word g n)

theorem total_pos (g : Arithmetic M) (n : N M) : 0 < totalWords g n := by
  let w := IU823FO.tab n (fun _ => (0 : N M))
  have u : Word g n w := asWord (graph_exists (Num.const 0)) (fun i _ => g.pos i)
  obtain ⟨_,a⟩ := counted (wordD g n) (word_bound g n)
  obtain ⟨i,l,_⟩ := (a.2 w).mp u
  exact llt (zle i) l

/-- Numbering a finite level and the elementary interval rule. Only
strictly interior binary intervals occur. No measure or continuity
statement is needed about rational ties. -/
structure RankAt (g : Arithmetic M) (L : Real M → Fn M) (n : N M) where
  seat : Fn M
  internal : Inside seat
  bound : ∀ w, Word g n w → seat w < totalWords g n
  inj : ∀ w v, Word g n w → Word g n v → seat w = seat v → w = v
  interval : ∀ w m X, Word g n w →
    Within (totalWords g n) m (seat w) (Cubical.rank X m) → IU823FO.tab n (L X) = w

namespace RankAt
variable (r : RankAt g L n)

def reserve (m z : N M) :=
  binaryWord m (ticket (totalWords g n) m (r.seat (hi z)) (lo z))

theorem reserveD (m : N M) : Inside (r.reserve m) :=
  let t := Num.norm (V.root M)
  graph_exists (binaryWordD m (ticketD _ _ ((FnV.fixed r.internal).call t.hi) t.lo))

theorem reserve_spec (v : times (S (S t)) (totalWords g n) ≤ pow m)
    (p : i < t) (a : Word g n w) :
    Level m (r.reserve m (cp i w)) ∧
    Cubical.number m (r.reserve m (cp i w)) = ticket (totalWords g n) m (r.seat w) i ∧
    Within (totalWords g n) m (r.seat w) (Cubical.number m (r.reserve m (cp i w))) := by
  have h := ticket_fits (total_pos g n) v (r.seat w) p
  obtain ⟨u,e⟩ := binary_spec (h.bound (r.bound _ a))
  simp only [reserve,lo_cp,hi_cp]
  exact ⟨u,e,by rw [e];exact h⟩

theorem pack (r : RankAt g L n) (k : N M) : Nonempty (Packing g L n k) := by
  obtain ⟨m,t,w,v,h,b⟩ := precision (total_pos g n) k
  refine ⟨⟨m,t,w,h,b,r.reserve m,r.reserveD m,fun _ _ p a =>
    (r.reserve_spec v p a).1,?_,?_⟩⟩
  · intro i x j y p a q c e
    obtain ⟨_,d,z⟩ := r.reserve_spec v p a
    obtain ⟨_,u,l⟩ := r.reserve_spec v q c
    rw [e] at d z
    have f := r.inj _ _ a c (z.unique l)
    rw [f] at d
    have g : i = j := cancel (d.symm.trans u)
    rw [g,f]
  intro i x X p a e
  have d := (r.reserve_spec v p a).2.2
  rw [e,Cubical.number_cyl] at d
  exact r.interval _ _ _ a d

end RankAt

theorem radix_marginals (ad : AD M) (d : DrawD L) (l : ∀ X, Range g (L X))
    (s : ∀ n, Nonempty (RankAt g L n)) (f : Programs g D₀)
    (e : Encoding g D₀ R r₀) (h : AE (fun Z => Encoding g D₀ Z (L Z))) (B : Real M) :
    FairSides D₀ B R :=
  sides ad d l (fun n k => (Classical.choice (s n)).pack k) f e h B

theorem radix_conditional (ad : AD M) (d : DrawD L) (l : ∀ X, Range g (L X))
    (s : ∀ n, Nonempty (RankAt g L n))
    (h : AE (fun Z => Encoding g D₀ Z (L Z))) (a : Inside x₀) (b : Range g x₀)
    (B : Real M) (i j : N M) :
    Fair D₀.unroll (fun R => name g.project (conditional g B x₀ i j (L R))) :=
  (conditional_transport a b B i j).fair ad d l (fun n k => (Classical.choice (s n)).pack k) h

end Product

end Directed
