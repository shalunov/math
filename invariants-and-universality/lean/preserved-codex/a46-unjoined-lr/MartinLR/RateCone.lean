import MartinLR.RateGrid
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Rates
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp MartinLR.Signed
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open Weighted (Process Ordering outcome leafOrder projected scaledHist)
variable {A B : N M} {c : Coins A} {b₀ : Coins B} {G : Real M → N M} {H : Process M}
open Weighted (aligned keyAt Catalog dataRow)
open FirstJump.Coding.Internal (wordsD stage_local)
variable {I₁ I₂ I₃ I₄ I₅ : Γ → N M}
open FirstJump.Minima.Internal (accessSelf)
open Rounding (distance)
open MartinLR.Tables MartinLR.Recovery.Hidden
open FirstJump.Internal.Shifted (AE)
open RR.Internal.Reading
variable {d' k' L : N M} {T R : Fn M} {I₆ I₇ : Γ → N M}

open FirstJump.Minima.Internal (uniform_of_le)
open FirstJump.Internal (AboveJump Shared Cofinal)
open MartinLR.Replay (Unresolved Reported)

theorem random_rates (ad : AD M) (h : Data F v₀ E i u β Δ) (a : Clock f)
    (p : AE (Settles Δ f e)) :
    OnCone (fun w => ∀ m, MartinLof w m → ∃ D Q, Computes (bit w) D ∧
      Computes (bit w) Q ∧ Accurate Δ f D Q w m e) := by
  obtain ⟨U,T,R,b,t,r,a₀⟩ := rates ad h a p
  refine ⟨join U (join (code T) (code R)),fun w z m v => ?_⟩
  obtain ⟨g,c,j⟩ := uniform_of_le ((join_l _ _).trans z)
  obtain ⟨l,k⟩ := v g U c j b
  have y := (join_r _ _).trans z
  let i := (kon l (o:=bit w)).pair ident
  have p := (codeRead t ((join_l _ _).trans y)).ap i
  have q := (codeRead r ((join_r _ _).trans y)).ap i
  exact ⟨_,_,p,q,accurate h a p.1 q.1 (a₀ l m k) w⟩

theorem obstruction (ad : AD M) (d : DegreeMap F)
    (h : Data F (first_full v₀) E i u β Δ) (q : OnCone (Unresolved F v₀ β Δ i)) :
    ∃ n l, ¬ AE (fun m => ∃ t, Temporal Δ (Signed.schedule (orderGrid Δ))
      (lo (hi (lo i))) m (cp n l) t) := by
  let f := Signed.schedule (orderGrid Δ)
  let e := lo (hi (lo i))
  have a := clock (order_majorant ad h).internal
  apply Classical.byContradiction
  intro z
  have v : AE (Settles Δ f e) := by
    apply ae_all (F:=fun j m => ∃ t, Temporal Δ f e m j t) ad
    · intro Γ C J X s w
      apply D.exN
      exact temporalD h a e w.up s.up (Num.norm (V.last C))
    intro j
    have b := Classical.byContradiction (fun u => z ⟨lo j,hi j,u⟩)
    rwa [Wang.lohi] at b
  obtain ⟨r,R⟩ := random_rates ad h a v
  obtain ⟨s,S⟩ := q
  let w := join r s
  obtain ⟨A,g⟩ := d.2.1 w
  obtain ⟨m,P,j,q,b,l,_,N,_⟩ := (S w (join_r _ _)).2.2.2 A g
  obtain ⟨D,Q,c,y,b⟩ := R w (join_l _ _) m l.1
  exact N D Q c y b

end MartinLR.Rates
