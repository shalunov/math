import MartinLR.RateMerge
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

variable {I₈ I₉ : Γ → N M}

open FirstJump.Internal (AboveJump Shared Cofinal)
open MartinLR.Replay (Unresolved Reported)
open FirstJump.Coding.Internal (Majorant)

theorem invalid_steady (h : Data F v₀ E i u β Δ) (a : Clock f)
    (p : g < orderLimit n) (y : ¬Ordering n g) (e l : N M) : AE (Steady Δ f e n l g) := by
  have z (x m r : Real M) (d k : N M) : entry Δ f x m e n d k l r g = 0 :=
    not_not.mp fun b => y (entry_valid h a p b)
  apply (FirstJump.Internal.Shifted.random_ae E).mono
  intro m _
  refine ⟨0,fun d _ => ⟨0,fun k _ d' _ => ⟨0,fun k' _ x r => ?_⟩⟩⟩
  rw [z,z,zero_stretch,zero_stretch,distance,(IU823FO.cut_le ..).mpr (refl _),p0,zero_stretch]
  exact zle _

def Failure (Δ : Real M → Real M) (i : N M) :=
  ∃ n l g, g < orderLimit n ∧ Ordering n g ∧
    ¬ AE (Steady Δ (Signed.schedule (orderGrid Δ)) (lo (hi (lo i))) n l g)

theorem single_order (ad : AD M) (d : DegreeMap F)
    (h : Data F (first_full v₀) E i u β Δ) (q : OnCone (Unresolved F v₀ β Δ i)) :
    Failure Δ i := by
  obtain ⟨n,l,v⟩ := obstruction ad d h q
  have a := clock (order_majorant ad h).internal
  apply Classical.byContradiction
  intro z
  apply v
  apply temporal_ae ad h a
  intro g b
  by_cases o : Ordering n g
  · exact Classical.byContradiction fun e => z ⟨n,l,g,b,o,e⟩
  exact invalid_steady h a b o _ _

def Alternative (F : Real M → M.obj) {K : Real M} (k : Full K) :=
  OrderedBranch F (first_full k) ∧ (Cofinal (Reported F K) ∨
    ∃ E i u β Δ, Data F (first_full k) E i u β Δ ∧ Majorant (Signed.pad (orderGrid Δ)) ∧
      OnCone (Unresolved F k β Δ i) ∧ Failure Δ i)

theorem through_rates (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt HYP F)) :
    (OnCone (AboveJump F) ∧ Cofinal (Shared F)) ∨
      ∃ K, ∃ k : Full K, OnCone (BoundedAt (Upper K) F) ∧
        OnCone (fun x => ¬AboveJump F x) ∧ Alternative F k := by
  rcases Replay.through_transcript ad dc d g b with w|⟨K,k,t,q,a,c⟩
  · exact .inl w
  refine .inr ⟨K,k,t,q,a,c.imp_right ?_⟩
  rintro ⟨E,i,u,β,Δ,s,p,z⟩
  exact ⟨E,i,u,β,Δ,s,p,z,single_order ad d s z⟩

theorem through_rates_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (g : ∃ b, ∀ x, TLe b x → ∀ A, IU823FO.read M G (IU823FO.degree x) = IU823FO.degree A →
      TLe x A ∧ ¬TLe A x)
    (b : PrintedBound HYP (pull M G)) :
    (∃ b, ∀ x, TLe b x → ∀ A, IU823FO.read M G (IU823FO.degree x) = IU823FO.degree A →
      TLe (jump x) A) ∨
      ∃ K, ∃ k : Full K, OnCone (fun x => ¬AboveJump (pull M G) x) ∧
        Alternative (pull M G) k := by
  have d := pull_degree f
  rcases through_rates ad dc d ((strict_exact d).mpr g) ((bound_exact d).mpr b) with
    ⟨p,_⟩|⟨K,k,_,q,c⟩
  · exact .inl ((jump_exact d).mp p)
  exact .inr ⟨K,k,q,c⟩

end MartinLR.Rates
