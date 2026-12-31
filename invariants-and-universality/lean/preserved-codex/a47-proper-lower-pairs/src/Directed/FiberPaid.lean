import Directed.FiberBound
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

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

theorem row_payment (h : Frame σ f) (d : Region M E) (l : Local k E) (w : a₁+1=pow n)
    (p : certified σ f (σ X) W)
    (q : Thin (fun x => E (decodeLaw W x)) (S (S n))) :
    Often (Predictor.supports (fun j => plus k (f j)) (stripAt σ)
      (fun x => ¬E x) a₁ (pow n)) (σ X) := by
  obtain ⟨t,z⟩ := encode (fun x => (d x).neg) l.neg
  have b : Thin (fun x => ¬Shift.panel t (decodeLaw W x)) (S (S n)) :=
    q.sub fun x a => not_not.mp fun r => a ((z _).mpr r)
  intro m
  obtain ⟨j,s,g⟩ := (p ⟨X,rfl⟩).2 t n b (plus m k)
  refine ⟨j,ll (leP _ _) s,?_⟩
  have c : Region M (bandAt σ (σ X) j) := fun x => h.bandD (RV.const _) (Num.const _) x
  have u := h.bandL (σ X) j
  have r := l.upward (ll (leQ _ _) (ll s (h.up j)))
  unfold discounted at g
  rw [show (fun x => ¬Shift.panel t x) = E from
    funext fun x => propext (by rw [z,not_not])] at g
  exact paid_later c (fun x => (d x).neg) u r.neg (leQ _ _) (pay_complement c d u r w g)

theorem thin_section {g : Real M → Real M}
    (ad : AD M) (h : Frame σ f) (d : Region M E) (l : Local k E) (r : Region M E₁)
    (s : ∀ X, E₁ X → certified σ f X (g X) ∧
      Thin (fun x => E (decodeLaw (g X) x)) (S (S (S (S n))))) :
    Thin (fun x => E₁ (σ x) ∧ E x) n := by
  obtain ⟨a,w⟩ : ∃ a, a+1=pow (S (S n)) := by
    rcases casesN (pow (S (S n))) with v|⟨a,v⟩
    · exact (ne_of_lt (pow_pos _) v.symm).elim
    exact ⟨a,(psum a).symm.trans v.symm⟩
  let T := fun x => E₁ (σ x)
  have v : Region M T := fun x => r (h.map x)
  have z : Supported T (fun x => ¬E x) a (pow (S (S n))) := by
    apply often_price ad h.map (univR M) (h.tables k) (fun x => (d x).neg)
      (fun _ => l.neg.upward (leP _ _)) v
    · intro x y _ _ b q
      change E₁ (σ y)
      exact b ▸ (show E₁ (σ x) from q)
    intro X e
    exact ⟨trivial,row_payment h d l w (s _ e).1 (s _ e).2⟩
  obtain ⟨P,m,p,x,y,i,j⟩ := z (S (S (S n)))
  have b := supported_thin p d x (fun x z c q => not_not.mp (y.neg x z c (not_not.mpr q))) w j
  apply (b.either (cheaper i (ll (le_of_lt (next _)) (le_of_lt (next _))))).sub
  rintro t ⟨u,g⟩
  exact or_iff_not_imp_right.mpr fun e => ⟨(not_not.mp e).mp u,g⟩

end Game

end Observation

end Directed
