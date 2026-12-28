import IU1772IndicesMatch
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Indices
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem add_pair (W : Space N) (am : A ∈ N) (gm : g ∈ N) (um : U ∈ N)
    (s : Transitive U) (ha : a ∈ A) (hx : x ∈ U)
    (h : Matched A g (table N A g U) a x) : pair a x ∈ table N A g U := by
  let R := insert (pair a x) (table N A g U)
  have m : R ∈ N := insert_mem W (W.pairing (W.down am ha) (W.down um hx)) (table_mem W am gm um)
  have sub : table N A g U ⊆ R := fun _ k => mem_insert_iff.mpr (.inr k)
  refine rel_pair.mpr ⟨ha,hx,R,m,?_,mem_insert _ _⟩
  intro b hb y hy p
  rcases mem_insert_iff.mp p with p|p
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp p
    exact h.grow sub
  exact (maximal s _ hb _ hy p).grow sub

variable {P : InternalForcing M} {G : Set P.Conditions}

theorem child (c : ClosedNames P.carrier A) (ha : a ∈ A)
    {p : P.Conditions} (k : pair b p.val ∈ a) : b ∈ A := by
  obtain ⟨z,hz,_,_,e⟩ := c a ha _ k
  exact (pair_inj.mp e).1.symm ▸ hz

theorem table_sound {a x : ZFSet.{u}} (c : ClosedNames P.carrier A) (s : Transitive U)
    (h : pair a x ∈ table N A (filterSet P G) U) : x = val P G a := by
  obtain ⟨ha,hx,_⟩ := rel_pair.mp h
  have r := maximal s _ ha _ hx h
  apply ZFSet.ext
  intro y
  rw [mem_val]
  constructor
  · intro hy
    obtain ⟨b,hb,p,hp,l,w⟩ := r.2 _ hy
    obtain ⟨v,rfl⟩ := mem_range.mp hp
    exact ⟨b,v.val,l,v.property,table_sound c s w⟩
  rintro ⟨b,p,l,m,rfl⟩
  obtain ⟨z,hz,w⟩ := r.1 b (child c ha l) _ ((mem_filterSet P G p).mpr m) l
  rw [← table_sound c s w]
  exact hz
termination_by a.rank
decreasing_by all_goals exact child_rank l

theorem table_exact {a : ZFSet.{u}} (W : Space N) (am : A ∈ N) (gm : filterSet P G ∈ N)
    (um : U ∈ N) (c : ClosedNames P.carrier A) (s : Transitive U)
    (v : ∀ a ∈ A, val P G a ∈ U)
    (ha : a ∈ A) : pair a (val P G a) ∈ table N A (filterSet P G) U := by
  refine add_pair W am gm um s ha (v _ ha) ⟨?_,?_⟩
  · intro b hb p hp l
    obtain ⟨q,rfl⟩ := mem_range.mp hp
    exact ⟨_,(mem_val P G _ _).mpr ⟨b,q.val,l,q.property,rfl⟩,
      table_exact W am gm um c s v hb⟩
  intro y hy
  obtain ⟨b,p,l,k,rfl⟩ := (mem_val P G _ _).mp hy
  have hb := child c ha l
  exact ⟨_,hb,_,(mem_filterSet P G p).mpr k,l,table_exact W am gm um c s v hb⟩
termination_by a.rank
decreasing_by all_goals exact child_rank l
end MixedBV.Ground.Relative.Native.Signed.Fusion.Indices
end
