import MartinLR.JointMass
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Distribution
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Refines present)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}} {b B m r s t v x y E : Real M} {d e g i j n q w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
variable {f a : Fn M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open RR.Internal.Cubical RR.Internal.Rounding


def index (d : N M) (x : Real M) (k i : N M) :=
  FirstJump.Majorants.Internal.slot (cp d i) x k

def response (E b : Real M) (d : N M) (x : Real M) (k n z i j : N M) :=
  stageMap (operator E b) n (cp (look z j) (index d x k i))

theorem response_family (E b : Real M) (d : N M) (x : Real M) (k n z : N M) :
    Weighted.Family (response E b d x k n z) := by
  intro Γ A I J i j
  let u := ((Num.const d).cp i).cp (Num.const (Cyl x k))
  exact (FnV.fixed (operator_inside E b)).call
    ((Num.const n).cp (((Num.const z).look j).cp u))

theorem Encodes.response_sum (a : Encodes E) (v : ev k ≤ n)
    (b x : Real M) (d l z j : N M) :
    sigma l (fun i => response E b d x k n z i j) ≤ pow n := by
  have h : (fun i => response E b d x k n z i j) =
      (fun i => FirstJump.Majorants.Internal.mass E b (chartAt (look z j)) (cp d i) n x k) :=
    funext fun i => reply_eq _ _ _ _ _ v
  rw [h]
  exact a.masses (RR.Internal.Energy.rational_brackets _) v b x d l

theorem Encodes.mean_sum (a : Encodes E) (v : ev k ≤ n) (b x : Real M) (d l z : N M) :
    sigma l (fun i => value (operator E b) n z (index d x k i)) ≤ pow (Cubical.depth n) := by
  have t : Weighted.Family (response E b d x k n z) := response_family E b d x k n z
  change sigma l (fun i => sigma (places n) (response E b d x k n z i)) ≤ _
  rw [Weighted.swap_sum t]
  apply ll (sigma_mono (Weighted.Family.sums t l) (inside_const (pow n)) (fun j _ => a.response_sum v b x d l z j))
  change Lottery.times (pow (stepSize n)) (pow n) ≤ _
  rw [power_left,Cubical.depth,pow,pow,stretch_assoc]
  exact refl _

def floor (f : Fn M) (d : N M) (x : Real M) (k p i : N M) :=
  lo (f (cp (index d x k i) p))

theorem floor_inside (v : Inside f) (d : N M) (x : Real M) (k p : N M) :
    Inside (floor f d x k p) := by
  let j := ((Num.const d).cp (Num.norm (V.root M))).cp (Num.const (Cyl x k))
  exact graph_exists ((FnV.fixed v).call (j.cp (Num.const p))).lo

def Simplex (f : Fn M) :=
  ∀ d (x : Real M) k p l, sigma l (floor f d x k p) ≤ pow p

theorem Encodes.simplex (a : Encodes E) (v : FixedPoint (operator E b) f) :
    Simplex f := by
  intro d x k p l
  let u := index d x k l
  obtain ⟨n,z,j,_,_,w⟩ := v.2.2 (S (plus u p)) (ev k)
  have y (i) (r : i < l) : index d x k i < S (plus u p) :=
    ltS.mpr (ll (cpMono (cpMono (refl _) (.inr r)) (refl _)) (leP _ _))
  let G := fun i => value (operator E b) n z (index d x k i)
  have g : Inside G := Weighted.Family.sums (Weighted.Family.flip (response_family E b d x k n z)) (places n)
  have t := floor_inside v.1.inside d x k p
  have sc {A : Fn M} (r : Inside A) (s : N M) : Inside (fun i => stretch (A i) s) :=
    graph_exists (stretchD ((FnV.fixed r).call (Num.norm (V.root M))) (Num.const _))
  have l₀ := sigma_mono (n:=l) (sc t (Cubical.depth n)) (sc g p)
    (fun i h => (w _ p (y _ h) (ltS.mpr (leQ _ _))).1)
  rw [Weighted.sigma_scale _ t,Weighted.sigma_scale _ g] at l₀
  apply cancel_stretch (n:=Cubical.depth n)
  apply ll l₀
  rw [pow,stretch_swap]
  exact stretch_mono p (a.mean_sum j b x d l z)

end MartinLR.Distribution
