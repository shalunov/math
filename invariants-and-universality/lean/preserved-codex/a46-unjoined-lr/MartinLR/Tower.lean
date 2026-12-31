import MartinLR.Frozen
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

/-- The second cube need only see the prefix. The original quadrature
may use a much larger grid, chosen after the public horizon. -/
theorem tower (h : Measured G) (a : Window b₀.width G) (z : l ≤ c.width) (x : Real M) :
    Energy.cond c (Energy.cond b₀ G c.width) l x =
      times A (Energy.cond b₀ G l x) := by
  let T := Energy.cond b₀ G c.width
  have v : Measured T := cm b₀ h _
  have u : Window c.width T := cw b₀ _ _
  obtain ⟨j,e⟩ := apart z
  apply D.ind (r:=fun j => ∀ l, plus l j = c.width → ∀ x,
    Energy.cond c T l x = times A (Energy.cond b₀ G l x)) _ _ _ j l e.symm x
  · apply D.allN
    let l := Num.norm (V.last (base M))
    apply D.imp ((l.add (Num.norm (V.root M)).up).eq (Num.const _))
    let x := RV.view (V.last (base M).up)
    exact allR ((condD c v l.up x).eq (timesD (Num.const A) (condD b₀ h l.up x)))
  · intro l g x
    rw [p0] at g
    rw [g]
    exact cond_full c u x
  intro j ih i g x
  have e : plus (S i) j = c.width := by rw [sp,←ps,g]
  apply ev_eq
  rw [←pair_cond c v u,ih _ e,ih _ e,←times_add,pair_cond b₀ h a,times_add]

def coarsen (b₀ : Coins B) (H : Process M) (l : N M) : Process M :=
  fun g => Energy.cond b₀ (H g) l

theorem coarse_scalar (b₀ : Coins B) (h : Energy.Scalar H) (l : N M) :
    Energy.Scalar (coarsen b₀ H l) := by
  intro Γ C I X i x
  exact Energy.massD b₀ (f:=fun z y => H (I z) (patch l (X z) y))
    (h i.up (patchD (Num.const l) x.up (pointD b₀ (Num.norm (V.last C)))))

theorem coarse_terminal (h : Weighted.Terminal b₀ H n k p) (c : Coins A) :
    Weighted.Terminal c (coarsen b₀ H c.width) n k (plus p b₀.width) :=
  ⟨coarse_scalar b₀ h.code _,fun _ _ => cw _ _ _,fun x => h.localOrder _ x,h.localCap _⟩

theorem coarse_project (h : Weighted.Terminal b₀ H n k p)
    (a : g < k) (z : l ≤ c.width) (x : Real M) :
    projected c (coarsen b₀ H c.width) l x g = times A (projected b₀ H l x g) :=
  tower (Energy.Scalar.row h.code g) (h.known g a) z x

end MartinLR.Signed
