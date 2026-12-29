import RR.ModelReadJoint
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4400000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}


open Listing Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy

open Reading

/-- The two enumeration indices and the actual joint-law field are fixed
before the start tape. The same positive set works for both reductions. -/
theorem recovery_at (ad : AD M) {g : Real M → Real M} {E : Real M}
    (w : Field (fun x => (g x).v)) (s : Small E) {b d : N M} (hb : ninth M ≤ b) (hd : primaryWidth b ≤ d) (he : auxiliaryWidth b d ≤ e)
    (inv : ∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
      degree (g x) = degree (g y)) :
    ∃ (J : Bi M) (T : Op M), BiD J ∧
      (∀ i, bit (parameter J) i = 1 ↔ High J (lo i) (sample (hi i)) (lo (hi i))) ∧
      ¬Thin (fun x => ¬AllOpen E x ∧ Listing.run T (visible g x) = parameter J ∧
        Listing.run (decode M) (join (parameter J) (Listing.graph x)) = visible g x)
        (eighth M) := by
  let A := moves (pow_pos d) (pow_pos e)
  obtain ⟨c,_⟩ := coins_at d
  obtain ⟨U,p,r,z,h,t⟩ := plan ad w s inv A (S b)
  let G := residue (pow d) (pow e) U (S b)
  let J := result A c r G g
  have u : fourthPower M ≤ b := ninth_width _ hb
  obtain ⟨a,v,l⟩ := clean_bound u hd he z
  have q := t G a v
  have j : BiD J := resultD A c r a.1 w
  have y (x) (l : G x) := result_good A c r a.1 w l
  have f := Lottery.fixed A c r a.1 w q.2.2
  have sim := Assembly.simulation (A:=A) (d:=d) (c:=c) ad rfl w a q j f y
  obtain ⟨T,o⟩ := Assembly.read_joint ad w hb hd he z c p r j sim
  have rev := reverse ad a.1 (visible_map w) (high_margins y (trigger_iff j))
  exact ⟨J,T,j,parameter_bit j,Assembly.shared_domain
    (cheaper l (ll (.inr (next _)) u)) (fun x a => h x (v x a)) o rev⟩

end RR.Internal
