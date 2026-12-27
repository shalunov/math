import GroundEnumeration1794

/-! Internal partition count, no collapse at both ordinals, continuum and power on the same Add filter. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

theorem Context.count_ge (l : Context V C R g e k) (hk : K ∈ V) (hd : D ∈ V)
    (part : Partitions V C R K D) : SetAtMost V K D := by
  obtain ⟨p,hp⟩ := l.gen.2.1
  have pc := PSet.subset_iff.mp l.gen.1 hp
  have pv := l.d.trans l.c pc
  apply l.d.map_bound hd hk (fun F y => pairSet p y ∈ F)
  · unfold Binary; ground_formula
  · exact fun _ _ _ _ a b t => (PSet.Mem.congr_right a).mp
      ((PSet.Mem.congr_left (pairSet_congr (.refl _) b)).mp t)
  · intro F hf
    exact ((part _ (l.d.trans hd hf)).mp hf).2.1.1 _ pc
  · intro y hy
    obtain ⟨F,hf,t⟩ := l.d.product l.c (l.d.single (l.d.trans hk hy))
    have eq (q : Obj.{u}) (hq : q ∈ C) (z : Obj.{u}) :
        pairSet q z ∈ F ↔ z.Equiv y := by
      rw [t]
      exact ⟨fun ⟨_,_,_,hw,h⟩ => (groundPair_inj h).2.trans (PSet.mem_singleton.mp hw),
        fun h => ⟨_,hq,_,PSet.mem_singleton.mpr h,.refl _⟩⟩
    refine ⟨_,(part _ hf).mpr ⟨?_,⟨?_,?_,?_⟩,?_⟩,(eq _ pc _).mpr (.refl _)⟩
    · intro z h
      obtain ⟨_,ha,_,hb,e'⟩ := (t _).mp h
      exact ⟨_,ha,_,(PSet.Mem.congr_left (PSet.mem_singleton.mp hb)).mpr hy,e'⟩
    · exact fun _ h _ _ _ _ a b => ((eq _ h _).mp a).trans ((eq _ h _).mp b).symm
    · exact fun _ h _ _ a _ u _ => (eq _ u _).mpr ((eq _ h _).mp a)
    · exact fun _ h => ⟨_,h,l.refl h,_,hy,(eq _ h _).mpr (.refl _)⟩
    · intro q h z _ m
      obtain ⟨_,a,_,b⟩ := m _ h (l.refl h)
      exact (eq _ h _).mpr ((eq _ a _).mp b)

section
open IU1637Cohen
variable {κ : Cardinal.{u+1}} {O : Obj.{u}} {k₀ : Add κ → Obj.{u}}
  {v : Carrier κ → Obj.{u}} {w : Carrier ℵ₀ × Bool → Obj.{u}}

theorem CohenBits.partition_count (c : CohenBits V K omegaCode H k₀ v w)
    (l : Context V C R g (regular (Add κ)) k₀) (s : SingularData V K M)
    (q : GroundPower V K Q) (ho : omegaCode ∈ K) (co : ¬Cofinal V omegaCode K) :
    PartitionCount V C R K := by
  obtain ⟨D,hd,t⟩ := l.d.cuts l.c l.r s.ground
  exact ⟨_,hd,t,l.d.enumerate s.ground s.ordinal s.initial hd
    (c.count_le l.d s q ho co l.o l.c l.r hd t) (l.count_ge s.ground hd t)⟩

theorem cohen_cardinals_17_9_4 (d : Ground V) (coll : Collection V) (hc : C ∈ V)
    (hr : R ∈ V) (o : OrderCode C R k₀) (gen : SetGeneric V C R g)
    (s : SingularData V K M) (q : GroundPower V K Q) (ho : omegaCode ∈ K)
    (co : ¬Cofinal V omegaCode K) (bits : CohenBits V K omegaCode H k₀ v w) :
    PartitionCount V C R K ∧ PreservedPower V C g K Q ∧ RealSize (byNames V C g) omegaCode K := by
  have l : Context V C R g (regular (Add κ)) k₀ := ⟨d,hc,hr,o,cohen_reflects κ,gen⟩
  have p := l.producer coll denseRegular
  have count := bits.partition_count l s q ho co
  exact ⟨count,p.preserved_power s q count,bits.continuum p s q count ho co⟩

end

end IU1794.Extension.Internal.Ordinary.Total
end
