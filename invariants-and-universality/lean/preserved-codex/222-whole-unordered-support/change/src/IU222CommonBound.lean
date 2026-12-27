import IU222TailCharge
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z W : Real M → Real M}
    {T U : N M → Real M → Prop} {i j w a b c d : N M} {r : Real M}

variable {f : Fn M}

theorem side_distance (h : ChangeData P X Y Z) (w : SignalD M W)
    (o : N M) (l : 0 < d) (a : Chart d f) (e : OrderedJumps P X Y Z r)
    (s : SideLaw P X Y Z W r)
    (u : FiniteVariation P X Y (Indexed Y Z) (readIndex Y Z r) o d r) :
    SquareChange P X Y W o d f r := by
  intro g
  let i := readIndex Y Z r
  obtain ⟨m,z⟩ := s.2.2.2.1 g o d l i 1 (S 1) (next 0) (next 1)
  obtain ⟨k,y⟩ := u g
  refine ⟨_,all_scales h.domain h.input h.left w o a r (horizonCost d m k) ?_⟩
  intro n t
  obtain ⟨b,j,v⟩ := y n (S (plus n t))
  have q := Sle.mp j
  have c := llt (zle _) q
  refine ⟨b,.inr (llt (leQ _ _) q),coarse_sum c (.inr (llt (leP _ _) q)) ?_ v⟩
  have R : Indices M (rowGap P X Y W o d b f) :=
    fun j r => rowGapD h.domain h.input h.left w o a (Num.const b) j r
  apply sum_after (F:=rowGap P X Y W o d b f) (G:=expectedJump P X Y Z i o d b)
    R (expectedJumpD h i o d b) n m
  · exact fun j l => row_charge h w g c e s.2.2.2.2 o j a ((z j l).mpr rfl)
  have g₀ := tally_bound (J:=rowGap P X Y W o d b f) R
    (row_bound h.domain h.input h.left w o b · · a) m r
  apply ll (wt_monoL _ g₀)
  rw [← wt_assoc m,wt_assoc (weighted m _),wt_comm (square b)]
  exact refl _

/-- One refined observation, and for each direction one finite cost
independent of every internal horizon and of the limiting grid. -/
theorem common_distance (ad : AD M) (h : ChangeData P X Y Z) (o : N M)
    (l : 0 < d) (a : Chart d f) : CommonDistance P X Y Z o d f := by
  have w : SignalD M (Together Y Z) := fun r => (h.left r).join (h.right r)
  apply ((posterior_energy ad h).both ((ordered_jumps ad h).both (ordered_jumps ad h.swap))).imp
  intro r g
  exact ⟨side_distance h w o l a g.2.1 g.1.1.2.1 (g.1.2.1 _ _ _),
    side_distance h.swap w o l a g.2.2 g.1.1.2.2 (g.1.2.2 _ _ _)⟩

theorem square_change (ad : AD M) (h : ChangeData P X Y Z) (o : N M)
    (l : 0 < d) (a : Chart d f) : AE M (SquareChange P X Y Z o d f) := by
  have w : SignalD M (Together Y Z) := fun r => (h.left r).join (h.right r)
  exact (common_distance ad h o l a).imp fun _ g =>
    through_common h.domain h.input h.left h.right w o a g.1 g.2

end IU222FO.Decode
