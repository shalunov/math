import IU1772StackAddresses
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Directory (M V U A r H Z : ZFSet.{u}) :=
  Z ∈ M ∧ ∀ i ∈ H, ∃ g ∈ M, Address M V U A r i g ∧ ∀ w, pair i w ∈ Z ↔ w = g

theorem directory (W : Space M) (h : Hyp M D L) (vm : V ∈ M) (iu : Indexed M U)
    (am : A ∈ M) (ir : Indexed M r) (ord : OrdinalSet r) (hm : H ∈ M) (id₀ : Indexed M D)
    (all : ∀ i ∈ H, ∃ n ∈ r, pair i n ∈ V ∧ insert i i ⊆ D ∧
      ∃ C ∈ M, C = Native.graphs M (insert i i) U A ∧
        ∃ X, Pow M (prod n C) X ∧ Below M X r) :
    ∃ Z, Directory M V U A r H Z := by
  have p := Indexed.product W h id₀ iu
  obtain ⟨Y,py⟩ := W.power p.1
  have q := Indexed.product W h ir (Indexed.power W h p py)
  obtain ⟨K,pk⟩ := W.power q.1
  have u := Indexed.product W h (Indexed.power W h q pk) ir
  obtain ⟨T,pt⟩ := W.power u.1
  let J₀ := pairSep (Address M V U A r) H T
  have v := ((two vm iu.1).cons am).cons ir.1
  have jm : J₀ ∈ M := relation W hm pt.1 v _
    (addressTest W (parameter v 2).up.up (parameter v 3).up.up
      (parameter v 1).up.up (parameter v 0).up.up Slot.new.up Slot.new)
  have ex (i) (m : i ∈ H) : ∃ g ∈ T, pair i g ∈ J₀ := by
    obtain ⟨n,nr,a,s,C,cm,eq,X,px,f,fm,j⟩ := all i m
    have l : C ⊆ Y := by
      intro x hx
      have k := graph_iff.mp (eq ▸ hx : x ∈ Native.graphs M (insert i i) U A)
      refine (py.2 x).mpr ⟨k.1,?_⟩
      intro y b
      obtain ⟨z,b₁,t,b₂,rfl⟩ := mem_prod.mp (k.2.1.1 b)
      exact pair_mem_prod.mpr ⟨s b₁,b₂⟩
    have ft : f ∈ T := by
      refine (pt.2 f).mpr ⟨fm,?_⟩
      intro z v
      obtain ⟨x,b,y,c,rfl⟩ := mem_prod.mp (j.1.1 v)
      obtain ⟨xm,o⟩ := (px.2 x).mp b
      refine pair_mem_prod.mpr ⟨(pk.2 x).mpr ⟨xm,?_⟩,c⟩
      intro t d
      obtain ⟨w,k,b',e,rfl⟩ := mem_prod.mp (o d)
      exact pair_mem_prod.mpr ⟨ord.1 _ nr _ k,l e⟩
    have im := W.down hm m
    have st : Step i (insert i i) :=
      ⟨mem_insert _ _,fun _ e => mem_insert_of_mem _ e,fun _ e => (mem_insert_iff.mp e).symm⟩
    exact ⟨_,ft,rel_pair.mpr ⟨m,ft,_,insert_mem W im im,st,n,nr,a,C,cm,
      (read_carrier W cm).mpr eq,_,px.1,(read_tables W px.1).mpr px,j⟩⟩
  obtain ⟨F,fm,fn,v⟩ := selected_fn W hm (Indexed.power W h u pt) jm ex
  refine ⟨F,fm,?_⟩
  intro i m
  obtain ⟨g,e,k⟩ := fn.2 _ m
  exact ⟨_,edge_right W fm e,(rel_pair.mp (v _ _ e)).2.2,fun w =>
    ⟨k w,fun p => p.symm ▸ e⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
