import IU1772FlipsTwins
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

def Writes (j z p : ZFSet.{u}) := Field p fun _ b => Field b fun _ g => pair j z ∈ g

def Active (j p : ZFSet.{u}) := Field p fun _ b => Field b fun a _ => j ∈ a

theorem writes_pack : Writes j z (pack a f b g) ↔ pair j z ∈ g := field_pair.trans field_pair
theorem active_pack : Active j (pack a f b g) ↔ j ∈ b := field_pair.trans field_pair

def writesTest {α : Type (u+1)} {ctx : Env N α} {d l m : α → ZFSet.{u}}
    (W : Space N) (j : Slot ctx d) (z : Slot ctx l) (p : Slot ctx m) :
    Test ctx (fun v => Writes (d v) (l v) (m v)) := by
  have tr : Transitive N := fun _ k _ w => W.down k w
  exact fieldTest tr p (fun v _ b => Field b fun _ g => pair (d v) (l v) ∈ g)
    (fieldTest tr Slot.new (fun (v : ZFSet.{u} × ZFSet.{u} × α) _ g => pair (d v.2.2) (l v.2.2) ∈ g)
      (Test.edge W j.up.up.up.up z.up.up.up.up Slot.new))

def activeTest {α : Type (u+1)} {ctx : Env N α} {d m : α → ZFSet.{u}}
    (W : Space N) (j : Slot ctx d) (p : Slot ctx m) :
    Test ctx (fun v => Active (d v) (m v)) := by
  have tr : Transitive N := fun _ k _ w => W.down k w
  exact fieldTest tr p (fun v _ b => Field b fun a _ => d v ∈ a)
    (fieldTest tr Slot.new (fun (v : ZFSet.{u} × ZFSet.{u} × α) a _ => d v.2.2 ∈ a)
      (Test.mem j.up.up.up.up Slot.new.up))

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

variable {a' f' b' g' : ZFSet.{u}}
theorem rows (p : (Q₀).Conditions) : Prep M n t e p.val :=
  (d₀.site_iff hi lbl).mp (ori p).property

theorem locks (p q : (Q₀).Conditions) (ep : p.val = pack a f b g)
    (eq : q.val = pack a' f' b' g') :
    (Q₀).le p q ↔ Lock a f a' f' ∧ Lock b g b' g' := by
  rw [Thin.le_iff]
  change pair p.val q.val ∈ (P₀).orderCode ↔ _
  rw [d₀.order_iff hi lbl,and_iff_right (rows d₀ hi lbl gen B p),
    and_iff_right (rows d₀ hi lbl gen B q)]
  have u := rows d₀ hi lbl gen B p
  have v := rows d₀ hi lbl gen B q
  rw [ep] at u
  rw [eq] at v
  obtain ⟨am,fm,bm,gm,_⟩ := rows_iff.mp u
  obtain ⟨am',fm',bm',gm',_⟩ := rows_iff.mp v
  rw [ep,eq]
  unfold Stronger
  simp only [rows_iff,am,fm,bm,gm,am',fm',bm',gm',true_and]

theorem writes_mono {p q : (Q₀).Conditions} (l : (Q₀).le p q)
    (h : Writes j z q.val) : Writes j z p.val := by
  obtain ⟨_,_,_,_,_,_,_,_,ep,_⟩ := rows d₀ hi lbl gen B p
  obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := rows d₀ hi lbl gen B q
  rw [ep,writes_pack]
  rw [eq,writes_pack] at h
  exact ((locks d₀ hi lbl gen B p q ep eq).mp l).2.2.1 h
end MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
end
