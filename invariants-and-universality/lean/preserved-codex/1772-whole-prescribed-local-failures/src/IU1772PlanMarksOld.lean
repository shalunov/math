import IU1772PlanMarksBound
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem old_small (W : Space M) (V : Space N) (sub : M ⊆ N) (ns : NoShort M N n)
    (it : Indexed M n) (o : OrdinalSet n) (tm : t ∈ M)
    (am : A ∈ N) (s : A ⊆ t) (sm : SmallIn N n A) : A ∈ M ∧ SmallIn M n A := by
  obtain ⟨i,l,oi,F,fm,k⟩ := sm
  have im := W.down it.1 l
  by_cases em : A = ∅
  · subst A
    have m := empty_mem W tm
    exact ⟨m,_,l,oi,identity_below W m fun _ u => (notMem_empty _ u).elim⟩
  have ex : ∃ a, a ∈ A := by
    by_contra! no
    exact em ((eq_empty _).mpr no)
  obtain ⟨a,ah⟩ := ex
  let R := pairSep (fun j x => pair x j ∈ F ∨ (x = a ∧ ¬∃ y ∈ A, pair y j ∈ F)) i A
  have p := (two fm am).cons (V.down am ah)
  have rm : R ∈ N := relation V (sub im) am p _
    ((Test.edge V Slot.new Slot.new.up (parameter p 1).up.up).or
      ((Test.eq Slot.new (parameter p 0).up.up).and
        (Test.someIn V (parameter p 2).up.up
          (Test.edge V Slot.new Slot.new.up.up (parameter p 1).up.up.up)).not))
  have fn : IsFunc i t R := by
    refine ⟨?_,?_⟩
    · intro x h
      obtain ⟨j,m,y,u,rfl,_⟩ := mem_pairSep.mp h
      exact pair_mem_prod.mpr ⟨m,s u⟩
    intro j m
    by_cases h : ∃ y ∈ A, pair y j ∈ F
    · obtain ⟨y,u,r⟩ := h
      refine ⟨_,rel_pair.mpr ⟨m,u,.inl r⟩,?_⟩
      intro x w
      exact k.2 _ _ _ ((rel_pair.mp w).2.2.resolve_right (fun z => z.2 ⟨_,u,r⟩)) r
    refine ⟨_,rel_pair.mpr ⟨m,ah,.inr ⟨rfl,h⟩⟩,?_⟩
    intro x w
    exact ((rel_pair.mp w).2.2.resolve_left (fun z => h ⟨_,(rel_pair.mp w).2.1,z⟩)).1
  have r := ns _ l _ tm _ rm fn
  have all (x) (u : x ∈ A) : ∃ j ∈ i, pair j x ∈ R := by
    obtain ⟨j,v,_⟩ := k.1.2 x u
    have ji := (pair_mem_prod.mp (k.1.1 v)).2
    exact ⟨_,ji,rel_pair.mpr ⟨ji,u,.inl v⟩⟩
  have w := two im r
  have hm : A ∈ M := by
    obtain ⟨B,bm,q⟩ := select W tm w (Test.someIn W (parameter w 0)
      (Test.edge W Slot.new input.up (parameter w 1).up))
    have e : B = A := ZFSet.ext fun x => (q x).trans
      ⟨fun ⟨_,_,_,u⟩ => (rel_pair.mp u).2.1,fun u => ⟨s u,all x u⟩⟩
    exact e ▸ bm
  have rev : pairSep (fun x j => pair j x ∈ R) A i ∈ M :=
    relation W hm im w _ (Test.edge W Slot.new Slot.new.up (parameter w 1).up.up)
  refine ⟨hm,i,l,oi,thin_relation W hm (indexed_part W it o l) rev ?_ ?_⟩
  · intro x u
    obtain ⟨j,m,e⟩ := all x u
    exact ⟨j,m,rel_pair.mpr ⟨u,m,e⟩⟩
  exact fun _ _ _ m v => (fn.2 _ (rel_pair.mp m).2.1).unique (rel_pair.mp m).2.2
    (rel_pair.mp v).2.2
end MixedBV.Ground.Relative.Native.Signed.Fusion.PlanMarks
end
