import IU1772CompatLock
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Compat
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem consequence {v w : El e → El e → Prop} (h : Scheme M t e v)
    (p : ∀ j k, v j k → w j k) : Scheme M t e w := by
  obtain ⟨C,R,x,m,b,a⟩ := h
  refine ⟨C,R,x,m,b,?_⟩
  intro z l r f c
  obtain ⟨i,y,v⟩ := a z l r f c
  exact ⟨i,y,fun _ h k _ m q => p _ _ (v _ h k _ m q)⟩

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi

include lbl in
theorem prep_scheme (h : Hyp M D L) (c : Capacity M n t e)
    {v : El e → ZFSet.{u}} (ev : Encoded M v) (l : ∀ j, v j ∈ (P₀).carrier) :
    Scheme M t e (fun j k => Joint P₀ (v j) (v k)) := by
  have W := d₀.space
  have em := c.upper.tm
  have xm := d₀.supports.1
  have ym := d₀.incidences.1
  have m := W.prod xm ym
  have parts (j : El e) : ∃ a f b g : ZFSet.{u}, v j = pack a f b g := by
    obtain ⟨a,_,f,_,b,_,g,_,eq,_⟩ := (d₀.site_iff hi lbl).mp (l j)
    exact ⟨a,f,b,g,eq⟩
  choose a f b g eq using parts
  have read (j) : Prep M n t e (pack (a j) (f j) (b j) (g j)) :=
    eq j ▸ (d₀.site_iff hi lbl).mp (l j)
  have res (j) : pack (a j) (f j) (b j) (g j) ∈ reservoir X Y := by
    rw [← eq]
    exact (fiber_iff.mp (l j)).1
  have enc : Encoded M (fun j => pair (pair (a j) (f j)) (pair (b j) (g j))) := by
    have e : v = fun j => pair (pair (a j) (f j)) (pair (b j) (g j)) := funext eq
    exact e ▸ ev
  have left (j) := (pair_mem_prod.mp (res j)).1
  have right (j) := (pair_mem_prod.mp (res j)).2
  obtain ⟨s,u⟩ := unpack W em m m left right enc
  obtain ⟨ca,cf⟩ := unpack W em xm ym
    (fun j => (pair_mem_prod.mp (left j)).1) (fun j => (pair_mem_prod.mp (left j)).2) s
  obtain ⟨cb,cg⟩ := unpack W em xm ym
    (fun j => (pair_mem_prod.mp (right j)).1) (fun j => (pair_mem_prod.mp (right j)).2) u
  have dt := c.lower.rt.1.1.1 _ c.lower.nt _ (d₀.true_labels hi lbl).1
  have k (j) := (rows_iff.mp (read j)).2.2.2.2
  have top := tier_scheme W h c dt hi (fun _ h => h) ca cf (fun j => (k j).1)
  have low := tier_scheme W h c dt hi (fun _ => c.lower.rt.1.1.1 _ c.lower.nt _) cb cg
    (fun j => (k j).2.1)
  refine consequence (top.combine W c low) ?_
  intro j k p
  obtain ⟨r,rh,v,u⟩ := merge W c (read j) (read k) p.1 p.2
  rw [eq j,eq k]
  exact ⟨r,(d₀.site_iff hi lbl).mpr rh,(d₀.order_iff hi lbl).mpr ⟨rh,read j,v⟩,
    (d₀.order_iff hi lbl).mpr ⟨rh,read k,u⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compat
end
