import RR.ModelUniformTail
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


open Trial Path

def Calibrated (a : Moves M) (c : Coins a.m) (i j : Op M) (g : Real M → Real M)
    (G : Real M → Prop) (J : Bi M) :=
  ∃ R : Op M, Solves c i j R ∧ Computes (Null M) (depth c) ∧
    Test (fun i x => hi (hi (hi i)) ≤
      score c R x (lo i) (lo (hi i)) (lo (hi (hi i)))) ∧
    (∀ x n w y t, Agree y t (depth c n) → trial R x n w y = trial R x n w t) ∧
    (∀ x, G x → ∀ n w l, labels w l (eight a.m) → G (Path.act a.T w l x) →
      ∀ y, trial R (visible g x) n (Path.encode w l) y = visible g (Path.act a.T w l x)) ∧
    ∀ k, ∃ U : Real M, Bound U k ∧ ∀ x, G x → ∀ n, k < n → ∀ w l, labels w l (eight a.m) →
      ¬OpenAt U k (Path.act a.T w l x) →
      Distance (trial R (visible g x) n (Path.encode w l))
        (J (Path.act a.T w l x)) n 1

def TapeRun (base W L E : Real M) (g : Real M → Real M) :=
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
      Simulation A d c p r g G J ∧ Calibrated A c p r g G J ∧
      (∀ n, Thin (fun x => pow (times n d) ≤ stretch (Trial.err A G n x) n) (ev n)) ∧
      (Thin (fun x => ¬ G x) b ∧
          (¬Thin (fun x => G x ∧ ¬ Below R (visible g x)) (eighth M) ∨ Represented base W L R E g))






theorem tape_run (ad : AD M) {b W L E : Real M} {g : Real M → Real M}
    (t : RateRun b W L E g) : TapeRun b W L E g := by
  intro d e z a l p A c
  obtain ⟨U,u,r,f,v,j,h,i,m,y,n,q,w,o,t₁,s,x⟩ := t d e z a l p c
  refine ⟨U,u,r,f,v,j,h,i,m,y,n,q,w,o,?_,t₁,s,x⟩
  obtain ⟨R,sol,d₁,t₂,g₁,g₂,g₃⟩ := o
  refine ⟨R,sol,d₁,t₂,g₁,g₂,fun k => ?_⟩
  obtain ⟨B,price,cap⟩ := tail_code ad a l p f k
  exact ⟨B,price,fun x u n h w l v z => distance_rate (g₃ x u n w l v) (cap _ z n h)⟩

def TapeFailure (F : Real M → M.obj) (b : Real M) :=
  ∀ W : Real M, ∃ v : Real M, OpenMass.Catalog W v ∧
    let B := law b v
    let q := reader M
    let a := name B q
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun x => (g x).v) ∧
      (∀ x, Reads C x (g x)) ∧ Small E ∧
      (∀ x, ¬AllOpen E x → TLe b (a x) ∧ TLe x (a x) ∧ F (a x) = degree (g x) ∧
        TLe (a x) (g x) ∧ ¬TLe (g x) (a x) ∧ ∀ r, TLe r (g x) → ¬MartinLof (a x) r) ∧
      (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
        degree (g x) = degree (g y)) ∧ TapeRun b W v E g




theorem tape_of_not_AD (p : ¬ ADTheorem.{u}) :
    ∃ M : Model.{u}, AD M ∧ DC M ∧ ∃ F : Real M → M.obj, DegreeMap F ∧
      OnCone (Raises F) ∧ ∃ b, TapeFailure F b := by
  obtain ⟨M,a,d,F,f,h,b,z⟩ := rate_of_not_AD p
  refine ⟨M,a,d,F,f,h,b,fun W => ?_⟩
  obtain ⟨L,v,g,C,E,j,k,l,t,r,w⟩ := z W
  exact ⟨L,v,g,C,E,j,k,l,t,r,tape_run a w⟩

end Assembly
end RR.Internal
