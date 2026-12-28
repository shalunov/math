import IU1772FlipsFresh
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

theorem twins (W : Space M) (dn : D ∈ n) (hi : i ∈ D) (c : Capacity M n t e)
    (bm : b ∈ M) (gm : g ∈ M) (v : Tier M e t n b g)
    (je : j ∈ e) (ke : k ∈ e) (ne : j ≠ k) (out : k ∉ b) (zt : z ∈ t)
    (fresh : ∀ i, pair i z ∉ g) :
    ∃ B ∈ M, ∃ F ∈ M, Tier M e t n B F ∧ Lock B F b g ∧
      pair j z ∈ F ∧ pair k z ∈ F ∧ ∀ u, g ⊆ u → pair j z ∈ u → pair k z ∈ u → F ⊆ u := by
  have jm := W.down c.upper.tm je
  have km := W.down c.upper.tm ke
  have zm := W.down c.lower.tm zt
  have h := insert_tier W (W.down c.lower.idx.1 dn) dn hi c.lower.idx.1 c.lower.reg
    c.lower.tm c.upper.tm v je zt fresh
  have am := insert_mem W jm bm
  have fm := insert_mem W (W.pairing jm zm) gm
  have x : k ∉ insert j b := fun u => (mem_insert_iff.mp u).elim (Ne.symm ne) out
  refine ⟨_,W.union am (singleton_mem W km),_,W.union fm (singleton_mem W (W.pairing km zm)),
    tier_union W c.lower.idx.1 c.lower.reg am (singleton_mem W km) h
      (one_point W dn hi c ke zt),
    Lock.trans (attach_lock x) (insert_lock fresh),
    mem_union.mpr (.inl (mem_insert _ _)),mem_union.mpr (.inr (mem_singleton.mpr rfl)),?_⟩
  intro u s l r a y
  rcases mem_union.mp y with v|v
  · exact (mem_insert_iff.mp v).elim (fun e => e.symm ▸ l) (fun z => s z)
  exact (mem_singleton.mp v).symm ▸ r

def erase (g j z : ZFSet.{u}) := g \ {pair j z}

theorem erase_iff : x ∈ erase g j z ↔ x ∈ g ∧ x ≠ pair j z := by
  rw [erase,mem_sdiff,mem_singleton]

theorem erase_lock (h : Lock b g a f) (miss : pair j z ∉ f) : Lock b (erase g j z) a f := by
  have sub : f ⊆ erase g j z := fun _ k => erase_iff.mpr ⟨h.2.1 k,fun e => miss (e ▸ k)⟩
  exact ⟨h.1,sub,fun _ l _ r ne _ => ⟨fun p => (h.2.2 _ l _ r ne _).mp
    ⟨(erase_iff.mp p.1).1,(erase_iff.mp p.2).1⟩,fun p => ⟨sub p.1,sub p.2⟩⟩⟩

theorem erase_tier (W : Space M) (hn : n ∈ M) (ht : t ∈ M) (he : e ∈ M)
    (gm : g ∈ M) (je : j ∈ e) (zt : z ∈ t) (v : Tier M e t n b g) :
    erase g j z ∈ M ∧ Tier M e t n b (erase g j z) := by
  have m := diff_mem W gm (singleton_mem W (W.pairing (W.down he je) (W.down ht zt)))
  refine ⟨m,v.1,fun _ l => v.2.1 (erase_iff.mp l).1,v.2.2.1,?_⟩
  intro i l
  have p := payload_mem' W ht m (W.down he l)
  exact ⟨p,small_sub W hn (v.2.2.2 _ l).2 p (fun _ k => payload_iff.mpr
    ⟨(payload_iff.mp k).1,(erase_iff.mp (payload_iff.mp k).2).1⟩)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
end
