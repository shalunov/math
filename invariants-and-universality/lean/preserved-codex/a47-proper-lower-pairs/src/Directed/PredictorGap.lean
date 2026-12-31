import Directed.MirrorFair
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

namespace PrefixGap
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
open Energy
variable {F G H₀ L U₀ V₀ : Real M → N M} {C₀ : Coins m} {φ ψ : Real M → Real M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {c : Coins m}
open Weight
open Wave
variable {A₁ A₂ B₁ B₂ : Weight c} {U₁ V₁ W₁ : Wave c}
open Product.Letter
variable {T₁ T₂ : Mirror M} {r r₁ r₂ : N M}

theorem flip_le (i : N M) (x : Real M) : TLe (flip i x) x := by
  have a := TLe.refl x
  exact ((Check.eq ident (kon i)).choose
    (Computes.ifz (a:=bit x) a (kon 1) (kon 0)) a).cong fun j => (flip_bit i x j).symm

theorem system_le (h : T₁ ∈ system M) (x : Real M) : TLe (T₁.run x) x := by
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact flip_le _ _
  · exact flip_le _ _
  all_goals exact shear_le _ _ _

theorem system_equiv (h : T₁ ∈ system M) (B x : Real M) :
    degree (join B x) = degree (join B (T₁.run x)) := by
  apply join_congr
  have t := system_le h (T₁.run x)
  rw [T₁.twice] at t
  exact (degree_eq _ _).mpr ⟨t,system_le h _⟩

open Predictor Labels
variable {D : Real M → Prop} {Φ : Real M → Real M} {τ : N M → Real M → N M}

def Responsive (D : Real M → Prop) (Φ : Real M → Real M) (k : N M)
    (τ : N M → Real M → N M) (h : Inside f) (x : Real M) :=
  ∀ T ∈ system M, D (T.run x) ∧ ∀ i, i < k →
    ∃ j, j < k ∧ degree (Consumer.column (Φ x) i) = degree (Consumer.column (Φ (T.run x)) j) ∧
      (∀ l, l < k → degree (Consumer.column (Φ x) i) =
        degree (Consumer.column (Φ (T.run x)) l) → l = j) ∧
      LimitedBill (actualTrack h i (Predictor.signal Φ τ i x) x)
        (actualTrack h j (Predictor.signal Φ τ j (T.run x)) (T.run x))

theorem all_changes (ad : AD M) (r : Labels.Rows B k Φ D) (u : TagD τ)
    (h : Inside f) (s : Predictor.Fits f k (Predictor.signal Φ τ)) :
    AE (fun x => D x ∧ AllMasks B Φ k τ h x ∧ Responsive D Φ k τ h x) := by
  have a : Reading.MapD Φ := fun x => r.field.graph x
  have p (g : List (Mirror M)) :
      AE (fun x => ∀ T ∈ g, D (T.run x) ∧ Coherent Φ k τ h x (T.run x)) := by
    induction g with
    | nil => exact r.full.mono fun _ _ _ t => (List.not_mem_nil t).elim
    | cons T g t =>
      have v : AE (fun x => D (T.run x)) := fun k => mirror_thin T (r.full k)
      apply ((v.both (tagged_transport ad (mirror_action T) a u h s)).both t).mono
      rintro x ⟨b,w⟩ y l
      rcases List.mem_cons.mp l with rfl|l
      · exact b
      exact w y l
  apply (r.full.both ((concurrent_change ad r u h s).both (p (system M)))).mono
  rintro x ⟨q,t,w⟩
  refine ⟨q,t,fun T l => ⟨(w T l).1,fun i y => ?_⟩⟩
  obtain ⟨j,n,b,m⟩ := r.matching q (w T l).1 (system_equiv l B x) y
  exact ⟨j,n,b,m,(w T l).2 i j y n b⟩

end PrefixGap

end Directed
