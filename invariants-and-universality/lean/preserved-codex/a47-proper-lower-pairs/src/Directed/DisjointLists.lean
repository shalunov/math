import Directed.ObservedDegrees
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

variable {O : Real M} {d : Design M}

def copies (J : Real M → M.obj) (F : Obs M) (σ : Real M → Real M)
    (m j : N M) (B X O : Real M) :=
  ∃ (n : N M) (L : ThinRows.Matrix M), ThinRows.Named L ∧ 0 < n ∧ n ≤ m ∧
    (∀ i, i < n → ∀ k, inFiber J B X O (L i k)) ∧
    (∀ i, i < n → ∀ i', i' < n → ∀ k l,
      degree (L i k) = degree (L i' l) → i = i' ∧ k = l) ∧
    ∀ k, CoversAt σ j (fun E => ∀ i, i < n → F (L i k) E)

/-- The left lists alone suffice, independently of any record alternative. -/
theorem copies_at (h : d.AtUpper J F μ w₀ P C B Q R O j) :
    copies J F (μ R) (w₀ j) j B (join P R) O := by
  obtain ⟨T,n,I,D,Z,pool,_,_,ρ,_,_,res,high,_⟩ := h
  refine ⟨n,fun i => d.saved I R Z i 0,fun i k => d.savedD I R Z i _ k,
    pool.1,pool.2.1,?_,?_,?_⟩
  · intro i b k
    simpa only [d.retained_left] using high i b (cp 0 k)
  · intro i b i' b' k l e
    obtain ⟨r,_,s⟩ := res.2.1 i b i' b' 0 0 k l e
    exact ⟨r,s⟩
  · intro k
    refine CoversAt.mono ?_ res.2.2.1
    intro E e v i b t
    have h := res.2.2.2.1 i b (cp 0 k) t E e
    rw [d.retained_left] at h
    exact h.mp (v i b)

theorem all_precisions (h : ∀ j, 0 < j → CoversAt σ j D₀) : AC (law σ) D₀ := by
  intro E e v k
  obtain ⟨n,q,l,g⟩ := h (S k) (ltS.mpr (zle _))
  obtain ⟨U,t,r⟩ := g E e v (S k)
  obtain ⟨W,w⟩ := mark_set (fun _ a => Mark U 0 a)
    (IU821FO.markD (RV.const _) (Num.const _) (Num.norm (V.root M)).hi)
  refine ⟨W,(bound_iff W k).mpr ?_,?_⟩
  · intro a
    have b : (⟨q,n⟩ : Dyad M) ≤ Dyad.unit (S k) := le_of_lt l
    have z := Dyad.le_le (r a) (Dyad.le_le (Dyad.mono b (Dyad.le_self _)) (Dyad.two_halves k))
    rw [show charge W k a = charge U 0 a from by
      unfold charge
      rw [show Hit W k a = Hit U 0 a from by funext u; simp only [Hit,w]]]
    exact z
  · intro x a
    obtain ⟨y,u,b⟩ := t x a
    exact ⟨y,(w _ _).mpr u,b⟩

end Observation

end Directed
