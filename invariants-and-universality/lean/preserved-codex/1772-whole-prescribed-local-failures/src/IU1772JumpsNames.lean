import IU1772RectanglesProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}
theorem count_roster (W : Space N) (sub : M ⊆ N) (fm : F ∈ N)
    (xm : X ∈ M) (b : Fits M e R) (ie : Indexed N e) (pc : Pow N X Y)
    (all : ∀ y ∈ Y, ∃ K ∈ R, Relative.Reads X F K y) :
    Below N Y e := by
  obtain ⟨w,m,r,s⟩ := reader_graph W (sub xm) fm (sub b.1) pc
  have k := lift_injection sub b.2
  refine compose_injections W pc.1 (sub b.1) ie.1
    (section_below W (indexed_below W ie (sub b.1) k) pc.1 m ⟨r,?_⟩) k
  intro y u
  obtain ⟨K,l,v⟩ := all y u
  exact ⟨K,l,(s K l y u).mpr v⟩

theorem read_filter (K : ZFSet.{u}) (s : K ⊆ prod X P.carrier)
    (p : ∀ x ∈ X, x ∈ Y ↔ ∃ q ∈ G, pair x q.val ∈ K) :
    Relative.Reads X (filterSet P G) K Y := by
  intro x j
  rw [p x j]
  constructor
  · rintro ⟨q,k,e⟩
    exact ⟨_,(mem_filterSet P G q).mpr k,e⟩
  rintro ⟨q,k,e⟩
  have m := (pair_mem_prod.mp (s e)).2
  exact ⟨⟨q,m⟩,(mem_filterSet P G ⟨q,m⟩).mp k,e⟩

theorem nice_read (B : GroundZF M) (h : Hyp M D L) (dn : D ∈ n) (hi : i ∈ D)
    (c : Capacity M n t e) (te : Next M t e)
    (f : Fits M e P.carrier) (cc : ChainCondition P e) (g : Generic P G)
    (b : Fits M t X) (W : Space N) (sub : M ⊆ N) (fm : filterSet P G ∈ N)
    (ie : Indexed N e) (pc : Pow N X Y)
    (old : ∀ y ∈ Y, y ∈ extension P G) : Below N Y e := by
  have U := ground_space P B
  have ix := indexed_below U (c.index U) f.1 f.2
  have em := c.upper.tm
  have p := c.short U h dn hi (c.join U
    ⟨b.1,compose_injections U b.1 c.lower.tm em b.2 (c.mid U).2⟩ f)
  apply count_roster W sub fm b.1 p ie pc
  intro y u
  obtain ⟨F,m,_,r⟩ := reading P B g b.1 (old y u)
  obtain ⟨K,km,l,q,ag⟩ := compress U h ix em te cc b.1 m
  have sz := cell_bound U h c f b km l (fun _ v => (q _ v).2)
  exact ⟨K,short_iff.mpr ⟨l,km,t,te.1,c.upper.reg.1.1,sz⟩,
    read_filter K l (fun x j => (r x j).trans (ag G g x j).symm)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
end
