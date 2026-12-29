import RR.ModelTrialCount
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


def Simulation (A : Moves M) (d : N M) (c : Coins A.m) (p r : Op M)
    (g : Real M → Real M) (G : Real M → Prop) (J : Bi M) :=
  ∃ z : Op M, Trial.Solves c p r z ∧
    Computes (Null M) (Trial.depth c) ∧
    Test (fun i x => hi (hi (hi i)) ≤
      Trial.score c z x (lo i) (lo (hi i)) (lo (hi (hi i)))) ∧
    (∀ x n w y t, Agree y t (Trial.depth c n) → Trial.trial z x n w y = Trial.trial z x n w t) ∧
    (∀ x, G x → ∀ n w l, Path.labels w l (eight A.m) → G (Path.act A.T w l x) →
      ∀ y, Trial.trial z (visible g x) n (Path.encode w l) y = visible g (Path.act A.T w l x)) ∧
    ∀ x, G x → ∀ n, Trial.Estimate A G z x (visible g x) J d n

theorem simulation (ad : AD M) {A : Moves M} {d : N M} {c : Coins A.m} {p r : Op M}
    {g : Real M → Real M} {G : Real M → Prop} {J : Bi M}
    (w : A.m = pow d) (t : Field (fun x => (g x).v)) (u : Clean A G)
    (v : WorksOn A g G p r) (j : BiD J) (f : J = update A c r J)
    (e : ∀ x, G x → ∀ y, J x y = visible g x) : Simulation A d c p r g G J := by
  obtain ⟨z,s⟩ := Trial.bank c p r
  exact ⟨z,s,Trial.depthPC c Computes.ident,Trial.score_test s Computes.ident.left
    Computes.ident.right.left Computes.ident.right.right.left Computes.ident.right.right.right,
    Trial.fixed_width c s,fun x h n _ _ b l => Trial.accurate s u t v h n b l,
    fun _ h => Trial.estimate ad u t v s w j e f h⟩

def Simulated (B E : Real M) (q : Op M) (g : Real M → Real M) :=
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
      Simulation A d c p r g G J ∧
      (FirstOverflow d (pow e) U b ∨
        (Thin (fun x => ¬ G x) b ∧
          (¬Thin (fun x => G x ∧ ¬ Below R (visible g x)) (eighth M) ∨ Expensive B R E q g)))


theorem simulated (ad : AD M) {B E : Real M} {q : Op M} {g : Real M → Real M}
    (g' : Field (fun x => (g x).v)) (h : Focus B E q g) : Simulated B E q g := by
  intro d e b l A c
  obtain ⟨U,p,r,w,v,a,t,i,j,u,y,f,s,z⟩ := h d e b l c
  exact ⟨U,p,r,w,v,a,t,i,j,u,y,f,s,simulation ad (A:=A) rfl g' a i j u y,z⟩

def SimulatedFailure (F : Real M → M.obj) (b : Real M) :=
  ∀ v : Real M,
    let B := law b v
    let q := reader M
    let a := name B q
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun x => (g x).v) ∧
      (∀ x, Reads C x (g x)) ∧ Small E ∧
      (∀ x, ¬AllOpen E x → TLe b (a x) ∧ TLe x (a x) ∧ F (a x) = degree (g x) ∧
        TLe (a x) (g x) ∧ ¬TLe (g x) (a x) ∧ ∀ r, TLe r (g x) → ¬MartinLof (a x) r) ∧
      (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
        degree (g x) = degree (g y)) ∧ Simulated B E q g

/-- Specialization to actual commuting recodings and their canonical
clean domain. Failure of the size estimate produces a finite witness
from this same domain construction, at the first offending step. -/
theorem simulation_of_not_AD (p : ¬ ADTheorem.{u}) :
    ∃ M : Model.{u}, AD M ∧ DC M ∧ ∃ F : Real M → M.obj, DegreeMap F ∧
      OnCone (Raises F) ∧ ∃ b, SimulatedFailure F b := by
  obtain ⟨M,a,d,F,f,h,b,z⟩ := focus_of_not_AD p
  refine ⟨M,a,d,F,f,h,b,fun v => ?_⟩
  obtain ⟨g,C,E,j,k,l,t,r,w⟩ := z v
  exact ⟨g,C,E,j,k,l,t,r,simulated a j w⟩

end Assembly
end RR.Internal
