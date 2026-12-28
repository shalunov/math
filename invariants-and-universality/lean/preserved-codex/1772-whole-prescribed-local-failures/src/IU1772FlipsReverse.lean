import IU1772FlipsBit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
local notation "U₀" => upper d₀ lbl
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "G₀" => upperFilter P₀ U₀ G
local notation "N₀" => extension U₀ G₀
local notation "N₁" => extension P₀ G
variable (B : GroundZF M)
local notation "gu₀" => upper_generic d₀ hi lbl gen
local notation "Q₀" => Thin.quotient P₀ U₀ B gu₀
local notation "H₀" => Thin.residual P₀ U₀ B gu₀ G
local notation "ori" => Thin.original P₀ U₀ B gu₀
theorem no_positive (p : (Q₀).Conditions) (a : Active j p.val) (wj : ¬ Writes j z p.val)
    (wk : Writes k z p.val) (ne : j ≠ k) (q : (Q₀).Conditions) (l : (Q₀).le q p) :
    ¬ Writes j z q.val := by
  obtain ⟨_,_,_,_,_,_,_,_,ep,_,v,_⟩ := rows d₀ hi lbl gen B p
  obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := rows d₀ hi lbl gen B q
  have ll := ((locks d₀ hi lbl gen B q p eq ep).mp l).2
  rw [ep,active_pack] at a
  rw [ep,writes_pack] at wj wk
  rw [eq,writes_pack]
  exact fun h => wj ((ll.2.2 _ a _ (pair_mem_prod.mp (v.2.1 wk)).1 ne z).mp
    ⟨h,ll.2.1 wk⟩).1

theorem reverse_bit (p : (Q₀).Conditions) (je : j ∈ e) (zt : z ∈ t)
    (wj : Writes j z p.val) (wk : Writes k z p.val) (ne : j ≠ k) :
    ∃ r : (Q₀).Conditions, (∀ q, (Q₀).le q r → ¬ Writes j z q.val) ∧
      ∀ s : (Q₀).Conditions, (Q₀).le p s → ¬ Writes j z s.val → (Q₀).le r s := by
  obtain ⟨a,am,f,fm,b,bm,g,gm,ep,u,v,l⟩ := rows d₀ hi lbl gen B p
  have W := d₀.space
  rw [ep,writes_pack] at wj wk
  obtain ⟨m,d⟩ := erase_tier W (W.down d₀.bound lbl.1) (W.down d₀.bound lbl.2.1)
    (W.down d₀.bound lbl.2.2.1) gm je zt v
  have prep : Prep M n t e (pack a f b (erase g j z)) :=
    rows_iff.mpr ⟨am,fm,bm,m,u,d,fun _ h => l (erase_iff.mp h).1⟩
  obtain ⟨s,hs,_,es⟩ := (over_iff (P := P₀) (Q := U₀) (G := G₀)).mp p.property |>.2
  have st := (pair_inj.mp (es.symm.trans ep)).1
  have rm : pack a f b (erase g j z) ∈ (Q₀).carrier :=
    (over_iff (P := P₀) (Q := U₀) (G := G₀)).mpr
      ⟨(d₀.site_iff hi lbl).mpr prep,s,hs,pair b (erase g j z),by rw [st]; rfl⟩
  let r : (Q₀).Conditions := ⟨_,rm⟩
  have er : r.val = pack a f b (erase g j z) := rfl
  refine ⟨r,no_positive d₀ hi lbl gen B r ?_ ?_ ?_ ne,?_⟩
  · rw [er,active_pack]
    exact (pair_mem_prod.mp (v.2.1 wj)).1
  · rw [er,writes_pack,erase_iff]
    exact fun h => h.2 rfl
  · rw [er,writes_pack,erase_iff]
    exact ⟨wk,fun h => ne (pair_inj.mp h).1.symm⟩
  intro x hx nx
  obtain ⟨_,_,_,_,_,_,_,_,ex,_⟩ := rows d₀ hi lbl gen B x
  rw [ex,writes_pack] at nx
  have k := (locks d₀ hi lbl gen B p x ep ex).mp hx
  exact (locks d₀ hi lbl gen B r x er ex).mpr ⟨k.1,erase_lock k.2 nx⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
end
