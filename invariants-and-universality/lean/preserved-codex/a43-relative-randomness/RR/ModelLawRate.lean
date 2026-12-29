import RR.ModelLawBridge
import RR.ModelTrialTail
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Assembly
open Listing Listing.Lottery Listing.Lottery.Shift Consumer Chart


open Listing.Lottery.Shift.Energy

def RateRun (base W L E : Real M) (g : Real M → Real M) :=
  ∀ d e b : N M, ninth M ≤ b → primaryWidth b ≤ d → auxiliaryWidth b d ≤ e →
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
      Simulation A d c p r g G J ∧
      (∀ n, Thin (fun x => pow (times n d) ≤ stretch (Trial.err A G n x) n) (ev n)) ∧
      (Thin (fun x => ¬ G x) b ∧
          (¬Thin (fun x => G x ∧ ¬ Below R (visible g x)) (eighth M) ∨ Represented base W L R E g))





theorem rate_run {b W L E : Real M} {g : Real M → Real M}
    (t : CatalogRun b W L E g) : RateRun b W L E g := by
  intro d e z a l p A c
  obtain ⟨U,u,r,f,v,j,k,i,n,y,m,q,w,o,s,x⟩ := t d e z (ninth_width _ a) l p c
  exact ⟨U,u,r,f,v,j,k,i,n,y,m,q,w,o,trial_tail a l p f,s,x⟩

def RateFailure (F : Real M → M.obj) (b : Real M) :=
  ∀ W : Real M, ∃ v : Real M, OpenMass.Catalog W v ∧
    let B := law b v
    let q := reader M
    let a := name B q
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun x => (g x).v) ∧
      (∀ x, Reads C x (g x)) ∧ Small E ∧
      (∀ x, ¬AllOpen E x → TLe b (a x) ∧ TLe x (a x) ∧ F (a x) = degree (g x) ∧
        TLe (a x) (g x) ∧ ¬TLe (g x) (a x) ∧ ∀ r, TLe r (g x) → ¬MartinLof (a x) r) ∧
      (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
        degree (g x) = degree (g y)) ∧ RateRun b W v E g



theorem rate_of_not_AD (p : ¬ ADTheorem.{u}) :
    ∃ M : Model.{u}, AD M ∧ DC M ∧ ∃ F : Real M → M.obj, DegreeMap F ∧
      OnCone (Raises F) ∧ ∃ b, RateFailure F b := by
  obtain ⟨M,a,d,F,f,h,b,z⟩ := catalog_of_not_AD p
  refine ⟨M,a,d,F,f,h,b,fun W => ?_⟩
  obtain ⟨L,v,g,C,E,j,k,l,t,r,w⟩ := z W
  exact ⟨L,v,g,C,E,j,k,l,t,r,rate_run w⟩

end Assembly
end RR.Internal
