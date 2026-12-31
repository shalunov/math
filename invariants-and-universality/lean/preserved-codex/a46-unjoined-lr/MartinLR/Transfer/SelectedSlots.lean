import MartinLR.Transfer.SelectedRead
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Reports
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

open IU8114.Finite
variable {e : N M} {T : Real M} {E : Real M → Prop}

open MartinLR.Hyp Pool Hierarchy
open Visits.Book.Slots.Forecast.Numeric
variable {K : Real M} {G : FirstJump.AttainmentInternal.Graph M}
variable {F : Real M → M.obj} {D d u v A₀ : Real M}

namespace Selection
variable {I H J : Γ → N M} {R S₀ T' U' : Γ → Real M} {W : Γ → Fn M}
variable {h : Full K} {z₀ : Real M} {q : N M} {Y : Real M}

variable {g β : Real M → Real M} {p l : N M}

variable {r₀ : Real M} {E₀ : Real M → Prop} {e₀ : N M}
variable (L : Slots x d E₀ e₀)

def Matches (r : Real M) (a : Fn M) := ∀ i,
  a i < L.len i ∧ ∀ s, L.len i ≤ s → L.read (cp i (Cyl r s)) = a i

theorem exact_stamp (v : Matches L r a) :
    Visits.Book.Slots.Joint.stamp L r = a := by
  funext i
  obtain ⟨b,p⟩ := v i
  dsimp only [Visits.Book.Slots.Joint.stamp]
  rw [p _ (refl _),ite_eq_left b]

theorem exact_menu {F : Real M} (v : Matches L r a)
    (u : Agree (Settling.guess F p (L.clock (L.len i)) (Cyl r (L.pos i))) D (L.len i))
    (j : N M) :
    Codes.report L.pos (L.estimate F) p i j r = menu (a i) j D := by
  obtain ⟨b,c⟩ := v i
  unfold Codes.report Slots.estimate
  simp only [lo_cp,hi_cp,c _ (le_of_lt (L.before i)),menu,
    cyl_eq (u.mono (ll (lo_le (a i)) (le_of_lt b)))]

theorem finite {o : BitOrder M} {F : Real M} (k : Matches L r a)
    (s : ¬Settling.late x L.clock r) (v : Minimum (join x r) m)
    (high : TLe x F) (p : MartinLof (join F r) m) (w : TLe D (join F r))
    (j : Codes.Eventually o L.pos (L.estimate F) r y) :
    ∃ n, ∀ i, n<i → ¬Defect o a D y i := by
  obtain ⟨p,b,g⟩ := L.guesses r s m F D v high p w
  obtain ⟨t,c⟩ := j p
  refine ⟨plus t b, fun i l => ?_⟩
  rintro ⟨d,h'⟩
  apply c _ (llt (leP _ _) l) d
  rwa [exact_menu L k (g i (ll (leQ _ _) (le_of_lt l)))]

/-- Slots packages a reader together with a base-oracle index. We use one actual
tape in the domain for that index. The separate Matches guarantee ranges over
every tape in the domain, with the original selector-oracle index throughout. -/
theorem slots (ad : AD M) (h : TLe (jump x) d) (w : Reader d β)
    (u : PathClass d E) (q : Total β E e) (r' : E r₀) :
    ∃ e₀, ∃ L : Slots x d (fun r => r=r₀) e₀, ∀ r, E r → ∀ a, Implements (β r) e a →
      Matches L r a := by
  obtain ⟨a,g,v,l,g₀,b⟩ := bounded w u q
  obtain ⟨c,t,hc,j,y⟩ := Settling.guesses ad x
  obtain ⟨k,s,inc,p⟩ := faster ((Computes.trans h t).ap v)
  obtain ⟨a₀,v₀⟩ := q _ r'
  have pc : Computes (bit (join d r₀)) a₀ := by
    have y := Computes.trans (join_l d r₀) v
    have z := Computes.tab (r:=fun _ => bit r₀) y ((join_r d r₀).ap ident.right)
    exact ((Computes.trans (join_l d r₀) g₀).ap (ident.pair z)).cong
      (fun i => (b r₀ r' a₀ v₀ i).2 _ (refl _))
  obtain ⟨e₀,m⟩ := Finite.compile pc
  have r : ∀ r, r=r₀ → ∀ f, Implements (join d r) e₀ f → ∀ i,
      f i<a i ∧ ∀ n, a i≤n → g (cp i (Cyl r n))=f i := by
    rintro _ rfl f w i
    rw [(w i _).mp (m.gives i)]
    exact b _ r' _ v₀ i
  refine ⟨e₀,⟨a,k,g,c,v,s,g₀,t,l,inc,fun i => llt (hc _) (p i),r,j,?_⟩,b⟩
  intro r m t F Y e f d g
  obtain ⟨p',b',h'⟩ := y r m t F Y e f d g
  exact ⟨p',b',fun i h => h' _ (ll h (SignStream.large v.1 l i)) _ (le_of_lt (p i))⟩
end Selection
end Reports
end MartinLR.Transfer
