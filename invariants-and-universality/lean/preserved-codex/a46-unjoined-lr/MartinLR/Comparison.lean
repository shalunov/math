import MartinLR.Align
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Signed
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open Weighted (Process Ordering outcome leafOrder projected scaledHist)
variable {A B : N M} {c : Coins A} {b₀ : Coins B} {G : Real M → N M} {H : Process M}

/-- The clopen comparison is independent of the excluded open set,
the lower output index and the sampled order process. The stage and
grid may be chosen after fixing a finite family of public cylinders. -/
def Comparison (Δ : Real M → Real M) (f : Fn M) (J : Weighted.Catalog x)
    (m : Real M) (e : N M) :=
  ∀ n L, ∃ d k ρ v₁ B, ∃ b₀ : Coins B,
    L ≤ d ∧ L ≤ k ∧ L ≤ b₀.width ∧ depth f d k ≤ b₀.width ∧
    ev (eight (orderLimit n)) ≤ pow ρ ∧
    ∀ l r, n ≤ l → l ≤ L →
      Close J m n l r b₀ (frozen Δ f x m e n d k (plus ρ v₁)) ρ v₁

theorem approximated (h : Data F v₀ E i u β Δ) (a : Clock f)
    (b : Weighted.Piece P x y J₀ j q (W β Δ f x m e))
    (u₀ : J₀.count = orderLimit) (v₁ : Comparison Δ f J₀ m e) :
    Weighted.Approximated P J₀ m (W β Δ f x m e) := by
  intro t l
  obtain ⟨s,b₁⟩ := uniform h a b t
  let c := L2.list (plus l s)
  have z : s ≤ c.width := leQ _ _
  refine ⟨_,c,leP _ _,fun n r => ?_⟩
  obtain ⟨d,k,ρ,v₂,B,b₀,z₁,z₂,z₃,D,u₁,A⟩ := v₁ n c.width
  have T : Weighted.Terminal b₀ (frozen Δ f x m e n d k (plus ρ v₂))
      n (J₀.count n) (plus ρ v₂) := by
    rw [u₀]
    exact terminal h a D _ _ _ _ _
  refine ⟨_,_,coarse_terminal T c,fun l t₀ v w => ⟨_,
    coarse_approx T (by rw [u₀]; exact u₁) w (A l t₀ v w) ?_ t⟩⟩
  intro g g₀
  rw [u₀] at g₀
  exact coarse_hist h a b (b₁ n r) z (ll z z₁) (ll z z₂) z₃ D w g₀ _ _

/-- The common mark and sample set are obtained before any clopen
catalog is supplied. The exact remaining comparison identifies the
additional information needed to obtain a weighted witness. -/
def Placed (F : Real M → M.obj) {K : Real M} (v₀ : Full K)
    (β Δ : Real M → Real M) (i : N M) (x : Real M) :=
  let f := schedule (orderGrid Δ)
  let e := lo (hi (lo i))
  Recovery.Reader x (v f x) ∧
  (∀ r, IU823FO.degree (join x r) = IU823FO.degree (v f x r)) ∧
  ∀ y, F x = IU823FO.degree y → ∃ m P j q b,
    Recovery.MarkAt (suffixOrder v₀).Lex x m ∧ ¬Thin (fun t => ¬OpenAt P 0 t) b ∧
    ∀ J : Weighted.Catalog x, J.count = orderLimit →
      Weighted.Piece P x y J j q (W β Δ f x m e) ∧
      (∀ d, ∃ l, ∀ n, n < d → ∀ r, Stable β Δ f x m P e n l r) ∧
      (Comparison Δ f J m e → ∃ r z a, MarkedWitness F K x y m P J j r z a)

theorem placed (ad : AD M) (dc : DC M) (d : DegreeMap F) (g : OnCone (Raises F))
    (p : OnCone (Preserves F)) (h : Data F v₀ E i u β Δ) :
    OnCone (Placed F v₀ β Δ i) := by
  have a := clock (order_majorant ad h).internal
  apply cone_map (order_reader ad dc d g p h)
  rintro x ⟨r,Z,w⟩
  refine ⟨r,Z,fun y e => ?_⟩
  obtain ⟨m,P,j,q,b,u,z,k⟩ := w _ e
  refine ⟨m,P,j,q,b,u,z,fun J l => ?_⟩
  obtain ⟨v₁,t⟩ := k J l
  exact ⟨v₁,uniform h a v₁,fun u => t (approximated h a v₁ l u)⟩

end MartinLR.Signed
