import IU1772RectangleMarksProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem innovations_bound (W : Space M) (c : Arithmetic M t e) (a : Profiles.Compare M t e C) :
    Thin.Bounded e (innovations e C) := by
  intro k ke
  obtain ⟨X,p,v,s,x,y⟩ := a.2 k ke
  have em := c.tm
  have tm := c.idx.1
  have o := c.rt.1.1
  let I := payload e (innovations e C) k
  have im : I ∈ M := payload_mem' W em (innovations_mem W em a.1) (W.down em ke)
  obtain ⟨F,fm,r⟩ := s
  have rm := inter_mem W fm (W.prod im p.1)
  have n := thin_relation W im (indexed_below W c.idx p.1 p.2) rm (by
    intro i l
    let j : El e := ⟨i,(payload_iff.mp l).1⟩
    exact ⟨_,x j,mem_inter.mpr ⟨(r j _).mpr rfl,pair_mem_prod.mpr ⟨l,x j⟩⟩⟩) (by
    intro i j z h b
    obtain ⟨i',i''⟩ := mem_inter.mp h
    obtain ⟨j',j''⟩ := mem_inter.mp b
    obtain ⟨ie,l⟩ := payload_iff.mp (pair_mem_prod.mp i'').1
    obtain ⟨je,q⟩ := payload_iff.mp (pair_mem_prod.mp j'').1
    have eq := ((r ⟨i,ie⟩ z).mp i').symm.trans ((r ⟨j,je⟩ z).mp j')
    rcases o.2.2 _ ie _ je with d|d|d
    · exact ((rel_pair.mp q).2.2 _ d ((y ⟨j,je⟩ ⟨i,ie⟩).mpr eq.symm)).elim
    · exact d
    exact ((rel_pair.mp l).2.2 _ d ((y ⟨i,ie⟩ ⟨j,je⟩).mpr eq)).elim)
  obtain ⟨b,be,g⟩ := small_bound W (high_index W em c.rt c.nt (Classical.choose_spec c.room).1) c.rt im (fun _ z => (payload_iff.mp z).1)
    ⟨t,c.nt,c.reg.1.1,compose_injections W im p.1 tm n p.2⟩
  exact ⟨b,be,fun _ m s => g (payload_iff.mpr ⟨m,s⟩)⟩

theorem select_pair (W : Space M) (c : Arithmetic M t e)
    {r₁ : El e → El e → Prop} (a : Scheme M t e r₁) :
    ∃ i j : El e, i.val ∈ j.val ∧ r₁ i j := by
  obtain ⟨C,R,q,m,b,w⟩ := a
  have em := c.tm
  have o := c.rt.1.1
  have cm := innovations_mem W em q.1
  have u := innovations_bound W c q
  have both : Thin.Bounded e (R ∪ innovations e C) := by
    intro i ie
    obtain ⟨j,je,r⟩ := b i ie
    obtain ⟨k,ke,s⟩ := u i ie
    obtain ⟨a,ae,b,d⟩ := exceed W em c.rt c.nt (Classical.choose_spec c.room).1 je ke
    exact ⟨a,ae,fun _ h g => (mem_union.mp g).elim
      (fun t => o.2.1 _ ae _ b _ (r _ h t)) (fun t => o.2.1 _ ae _ d _ (s _ h t))⟩
  obtain ⟨D,dn,i,hi⟩ := c.room
  obtain ⟨z,k,cf,_⟩ := reflecting W em c.rt c.nt c.reg dn hi
    (W.union m cm) both c.nt
  obtain ⟨ze,hz,nz,l⟩ := mem_sep.mp k
  let Z : El e := ⟨z,ze⟩
  obtain ⟨p,pz,y⟩ := w Z hz nz cf (fun _ d _ g v => l _ d _ g (mem_union.mpr (.inl v)))
  obtain ⟨s,sz,ps⟩ := hz p pz
  have se := o.1 _ ze _ sz
  obtain ⟨_,_,v,_,_,r⟩ := q.2 s se
  obtain ⟨j,⟨je,b,min⟩,_⟩ := o.least (d := fun d => ∃ h : d ∈ e, v Z = v ⟨d,h⟩)
    ⟨z,ze,ze,rfl⟩
  obtain ⟨_,eq⟩ := b
  let J : El e := ⟨j,je⟩
  have jz : j ∈ z := by
    apply l s sz j je
    refine mem_union.mpr (.inr (rel_pair.mpr ⟨se,je,?_⟩))
    intro i ij h
    have ie := o.1 _ je _ ij
    exact min _ ij ⟨ie,eq.trans ((r J ⟨i,ie⟩).mp h)⟩
  exact ⟨J,Z,jz,y _ sz ps J jz ((r Z J).mpr eq)⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
end
