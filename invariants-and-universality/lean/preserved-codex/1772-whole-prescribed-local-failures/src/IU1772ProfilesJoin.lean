import IU1772ProfilesCompare
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 180000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {r₁ r₂ : El e → El e → Prop}

theorem Scheme.combine (W : Space M) (c : Capacity M n t e) (a : Scheme M t e r₁)
    (b : Scheme M t e r₂) : Scheme M t e (fun i j => r₁ i j ∧ r₂ i j) := by
  obtain ⟨C,R,x,m,p,u⟩ := a
  obtain ⟨A,S,y,l,q,w⟩ := b
  have he := c.upper.tm
  have o := c.upper.rt.1.1
  refine ⟨_,_,Compare.combine W he c.lower.tm c.upper.sq x y,W.union m l,?_,?_⟩
  · intro i ie
    obtain ⟨j,je,r⟩ := p i ie
    obtain ⟨k,ke,s⟩ := q i ie
    obtain ⟨a,ae,b,d⟩ := exceed W he c.upper.rt c.upper.nt c.lower.nt je ke
    exact ⟨a,ae,fun _ h g => (mem_union.mp g).elim
      (fun t => o.2.1 _ ae _ b _ (r _ h t)) (fun t => o.2.1 _ ae _ d _ (s _ h t))⟩
  intro z hz nz cf h
  obtain ⟨k,kz,r⟩ := u z hz nz cf (fun _ t _ y p => h _ t _ y (mem_union.mpr (.inl p)))
  obtain ⟨j,jz,s⟩ := w z hz nz cf (fun _ t _ y p => h _ t _ y (mem_union.mpr (.inr p)))
  have oz := o.sub z.property
  obtain ⟨i,iz,a,b⟩ := join_cut oz hz kz jz
  refine ⟨i,iz,?_⟩
  intro d dz id v vz k
  obtain ⟨l,p⟩ := mem_inter.mp k
  exact ⟨r _ dz (oz.2.1 _ dz _ id _ a) _ vz l,s _ dz (oz.2.1 _ dz _ id _ b) _ vz p⟩

def innovations (e C : ZFSet.{u}) :=
  pairSep (fun k i => ∀ j ∈ i, pair k (pair i j) ∉ C) e e

theorem innovations_mem (W : Space M) (em : e ∈ M) (cm : C ∈ M) :
    innovations e C ∈ M := by
  have v := two cm em
  exact relation W em em v _ (Test.every W Slot.new
    (markTest W Slot.new.up.up Slot.new.up Slot.new (parameter v 0).up.up.up).not)

theorem innovation_small (W : Space M) (c : Capacity M n t e) (a : Compare M t e C) :
    Thin.Bounded e (innovations e C) := by
  intro k ke
  obtain ⟨X,p,v,s,x,y⟩ := a.2 k ke
  have em := c.upper.tm
  have tm := c.lower.tm
  have o := c.upper.rt.1.1
  let I := payload e (innovations e C) k
  have im : I ∈ M := payload_mem' W em (innovations_mem W em a.1) (W.down em ke)
  obtain ⟨F,fm,r⟩ := s
  have rm := inter_mem W fm (W.prod im p.1)
  have n := thin_relation W im (indexed_below W c.upper.idx p.1 p.2) rm (by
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
  obtain ⟨b,be,g⟩ := small_bound W (c.index W) c.upper.rt im (fun _ z => (payload_iff.mp z).1)
    ⟨t,c.upper.nt,c.upper.reg.1.1,compose_injections W im p.1 tm n p.2⟩
  exact ⟨b,be,fun _ m s => g (payload_iff.mpr ⟨m,s⟩)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
end
