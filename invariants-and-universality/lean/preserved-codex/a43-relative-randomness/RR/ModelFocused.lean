import RR.ModelFirstSpill
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Assembly
open Listing Listing.Lottery Listing.Lottery.Shift Consumer Chart

def Focus (B E : Real M) (q : Op M) (g : Real M → Real M) :=
  ∀ d e b : N M, eighth M ≤ b →
    let A := moves (pow_pos d) (pow_pos e)
    ∀ c : Coins A.m, ∃ (U : Real M) (p r : Op M), Bound U (S b) ∧
      (∀ x, ¬OpenAt U (S b) x → ¬AllOpen E x) ∧
      let G := residue (pow d) (pow e) U (S b)
      let J := result A c r G g
      let R := parameter J
      Clean A G ∧ (∀ x, G x → ¬OpenAt U (S b) x) ∧
      WorksOn A g G p r ∧
      BiD J ∧ J = update A c r J ∧
      (∀ x, G x → ∀ y, J x y = visible g x) ∧
      (∀ i, bit R i = 1 ↔ High J (lo i) (sample (hi i)) (lo (hi i))) ∧
      Thin (fun x => G x ∧ ¬ Below (visible g x) (join R (graph x))) (eighth M) ∧
      (FirstOverflow d (pow e) U b ∨
        (Thin (fun x => ¬ G x) b ∧
          (¬Thin (fun x => G x ∧ ¬ Below R (visible g x)) (eighth M) ∨ Expensive B R E q g)))

theorem focus {B E : Real M} {q : Op M} {g : Real M → Real M}
    (h : Barrier B E q g) : Focus B E q g := by
  intro d e b l A c
  obtain ⟨U,p,r,w,v,z⟩ := h A c (S b)
  let G := residue (pow d) (pow e) U (S b)
  have a : Clean A G := residue_clean _ _ _ _ _ _
  have t := residue_safe (pow d) (pow e) U (S b)
  obtain ⟨i,j,u,y,f,s,x⟩ := z G a t
  refine ⟨U,p,r,w,v,a,t,i,j,u,y,f,s,?_⟩
  by_cases k : Thin (fun x => ¬ G x) b
  · exact .inr ⟨k,x (cheaper k l)⟩
  exact .inl (first_overflow w k)

def FocusFailure (F : Real M → M.obj) (b : Real M) :=
  ∀ v : Real M,
    let B := law b v
    let q := reader M
    let a := name B q
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun x => (g x).v) ∧
      (∀ x, Reads C x (g x)) ∧ Small E ∧
      (∀ x, ¬AllOpen E x → TLe b (a x) ∧ TLe x (a x) ∧ F (a x) = degree (g x) ∧
        TLe (a x) (g x) ∧ ¬TLe (g x) (a x) ∧ ∀ r, TLe r (g x) → ¬MartinLof (a x) r) ∧
      (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
        degree (g x) = degree (g y)) ∧ Focus B E q g

/-- Specialization to actual commuting recodings and their canonical
clean domain. Failure of the size estimate produces a finite witness
from this same domain construction, at the first offending step. -/
theorem focus_of_not_AD (p : ¬ ADTheorem.{u}) :
    ∃ M : Model.{u}, AD M ∧ DC M ∧ ∃ F : Real M → M.obj, DegreeMap F ∧
      OnCone (Raises F) ∧ ∃ b, FocusFailure F b := by
  obtain ⟨M,a,d,F,f,h,b,z⟩ := failure_of_not_AD p
  refine ⟨M,a,d,F,f,h,b,fun v => ?_⟩
  obtain ⟨g,C,E,j,k,l,t,r,w⟩ := z v
  exact ⟨g,C,E,j,k,l,t,r,focus w⟩

end Assembly
end RR.Internal
