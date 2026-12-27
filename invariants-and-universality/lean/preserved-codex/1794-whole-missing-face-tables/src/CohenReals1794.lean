import CohenBits1794

/-! Lower and upper comparisons in the very same Add extension. No outer count of the extension reals is used. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen
variable {κ : Cardinal.{u+1}} {O : Obj.{u}} {k : Add κ → Obj.{u}}
  {v : Carrier κ → Obj.{u}} {w : Carrier ℵ₀ × Bool → Obj.{u}}

def RealSize (U O K : Obj.{u}) :=
  ∃ S ∈ U, FullSubsets U O S ∧ SetBijection U K S

theorem CohenBits.distinct (bits : CohenBits V K O H k v w)
    (p : Producer V C R g (regular (Add κ)) k) (hk : K ∈ V) (ho : O ∈ V)
    (hx : x ∈ K) (hy : y ∈ K) (a : MatrixRow O H g x z) (b : MatrixRow O H g y z) :
    x.Equiv y := by
  by_contra ne
  have d := p.context.d
  have hc := p.context.c
  have hr := p.context.r
  have hv := d.trans hk hx
  have hu := d.trans hk hy
  have hh := bits.data
  have fm : Formula V (SplitRows C R O H x y) := by unfold SplitRows tag3; ground_formula
  obtain ⟨D,hd,m⟩ := d.sep hc _ fm
  have gen := p.context.gen
  obtain ⟨q,hq,r⟩ := gen.2.2.2.2 D hd (PSet.subset_iff.mpr fun _ h => ((m _).mp h).1)
    (fun _ h => by
      obtain ⟨_,hu,t,e⟩ := bits.split p.context.o hx hy ne h
      exact ⟨_,hu,(m _).mpr ⟨hu,t⟩,e⟩)
  obtain ⟨n,hn,e,t⟩ := ((m _).mp r).2
  obtain ⟨_,hg,l⟩ := (b _ hn).mp ((a _ hn).mpr ⟨_,hq,e⟩)
  obtain ⟨_,hf,le⟩ := gen.2.2.2.1 _ hq _ hg
  exact t _ (PSet.subset_iff.mp gen.1 hg) l ⟨_,PSet.subset_iff.mp gen.1 hf,le⟩

theorem CohenBits.continuum (bits : CohenBits V K O H k v w)
    (p : Producer V C R g (regular (Add κ)) k)
    (s : SingularData V K M) (q : GroundPower V K Q)
    (count : PartitionCount V C R K) (ho : O ∈ K) (co : ¬Cofinal V O K) :
    RealSize (byNames V C g) O K := by
  have ov := p.context.d.trans s.ground ho
  have old := PSet.subset_iff.mp p.old
  obtain ⟨S,hs,ps⟩ := p.powers _ (old ov)
  obtain ⟨F,hf,fn,m⟩ := p.read_matrix s.ground ov bits.data hs ps
  refine ⟨_,hs,ps,p.context.bijection (old s.ground) hs s.ordinal hf fn ?_
    (p.real_at_most s q count ho co hs ps)⟩
  intro y hy x hx z hz u r
  exact bits.distinct p s.ground ov hx hz ((m _ hx _ hy).mp u) ((m _ hz _ hy).mp r)

end IU1794.Extension.Internal.Ordinary.Total
end
