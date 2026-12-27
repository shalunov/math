import OrdinalSquares1794

/-! No collapse at any old initial ordinal above K. Possible-value graphs
on J times C and their size comparisons live in the very same V. -/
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

theorem Context.initial_above (l : Context V C R g e k) (c : Collection V)
    (hk : K ∈ V) (init : SetInitial V K) (sq : Squared V K)
    (ha : a ∈ K) (hb : b ∈ K) (ne : ¬a.Equiv b) (small : SetAtMost V C K)
    (hq : Q ∈ V) (oq : OrdinalDomain Q) (kq : K ∈ Q) (iq : SetInitial V Q) :
    SetInitial (byNames V C g) Q := by
  intro J hj le
  have jv := l.d.trans hq hj
  have old := PSet.subset_iff.mp (old_included l.d c l.c l.gen)
  obtain ⟨f,hf,fn,s⟩ := l.total_cover (old hq) (old jv) kq le
  obtain ⟨t,ht,h⟩ := l.decision c jv hq kq hf fn
  have hc := l.c
  obtain ⟨U,hu,prod⟩ := l.d.product jv hc
  obtain ⟨i,hi,bnd⟩ := l.d.short_times hk init sq ha hb ne hq oq kq hj hc small hu prod
  apply iq _ hi
  refine l.d.compose hq hu (l.d.trans hq hi) ?_ bnd
  let m (z y : Obj.{u}) := ∃ x ∈ J, ∃ p ∈ C, z.Equiv (pairSet x p) ∧ tag3 x y p ∈ t
  apply l.d.map_bound hu hq m
  · unfold Binary m tag3; ground_formula
  · rintro z y w v ez ey ⟨_,hx,_,hp,u,e'⟩
    exact ⟨_,hx,_,hp,ez.symm.trans u,(PSet.Mem.congr_left (pairSet_congr
      (pairSet_congr (.refl _) ey) (.refl _))).mp e'⟩
  · rintro z _ y hy w hw ⟨x,hx,p,hp,u,v⟩ ⟨_,_,_,_,u',v'⟩
    obtain ⟨ex,ep⟩ := groundPair_inj (u'.symm.trans u)
    obtain ⟨r,er⟩ := (l.o.carrier _).mp hp
    exact h.unique _ hx r _ hy _ hw ((PSet.Mem.congr_left (pairSet_congr
      (.refl _) er)).mp v) ((PSet.Mem.congr_left (pairSet_congr
      (pairSet_congr ex (.refl _)) (ep.trans er))).mp v')
  · intro y hy
    obtain ⟨_,hx,_,hp,m⟩ := h.cover l.o s y hy
    exact ⟨_,(prod _).mpr ⟨_,hx,_,hp,.refl _⟩,_,hx,_,hp,.refl _,m⟩

structure SingularData (V K M : Obj.{u}) : Prop where
  ground : K ∈ V
  ordinal : OrdinalDomain K
  initial : SetInitial V K
  limit : StrongLimitCode V K
  short : M ∈ K
  sequence : Cofinal V M K

theorem SingularData.two (s : SingularData V K M) :
    ∃ b ∈ K, ¬M.Equiv b := by
  obtain ⟨_,_,_,f⟩ := s.sequence
  obtain ⟨_,_,_,hb,_,m⟩ := f _ s.short
  exact ⟨_,hb,fun e' => PSet.mem_wf.irrefl.irrefl M ((PSet.Mem.congr_right e').mpr m)⟩

theorem SingularData.square (s : SingularData V K M) (d : Ground V) : Squared V K :=
  d.square_limit s.ground s.ordinal s.initial s.limit s.sequence

structure GroundPower (V K Q : Obj.{u}) : Prop where
  ground : Q ∈ V
  ordinal : OrdinalDomain Q
  above : K ∈ Q
  initial : SetInitial V Q
  subsets : ∃ S ∈ V, FullSubsets V K S ∧ SetBijection V Q S

structure PreservedPower (V C g K Q : Obj.{u}) : Prop where
  kappa : SetInitial (byNames V C g) K
  power : SetInitial (byNames V C g) Q
  size : SetAtMost V C K
  product : ∃ T ∈ V, Cartesian K C T ∧ SetAtMost V T K
  subsets : ∃ S ∈ byNames V C g, FullSubsets (byNames V C g) K S ∧
    SetBijection (byNames V C g) Q S

theorem Producer.preserved_power (p : Producer V C R g e k) (s : SingularData V K M)
    (q : GroundPower V K Q) (count : PartitionCount V C R K) :
    PreservedPower V C g K Q := by
  have l := p.context
  obtain ⟨_,_,u⟩ := (catalogue_iff s.ground).mp count
  obtain ⟨_,hb,ne⟩ := s.two
  have small := l.order_size u s.short hb ne
  have sq := s.square l.d
  obtain ⟨T,ht,prod⟩ := l.d.product s.ground l.c
  have kk := l.d.inclusion s.ground s.ground (PSet.subset_iff.mpr fun _ h => h)
  have bound := l.d.square_le s.ground sq s.ground l.c kk small ht prod
  obtain ⟨S,hs,old,bij⟩ := q.subsets
  obtain ⟨W,hw,w⟩ := l.powers (PSet.subset_iff.mp p.old s.ground)
  exact ⟨l.initial_kappa p.collection s.ground s.ordinal s.initial s.limit s.short s.sequence count,
    l.initial_above p.collection s.ground s.initial sq s.short hb ne small q.ground q.ordinal
      q.above q.initial,small,⟨_,ht,prod,bound⟩,_,hw,w,
    l.power_bijection p.collection s.ground q.ground q.ordinal hs old bij ht prod bound hw w⟩

theorem internal_power_17_9_4 [Separated C R] (d : Ground V) (c : Collection V)
    (hc : C ∈ V) (hr : R ∈ V) (h : SetGeneric V C R g)
    (s : SingularData V K M) (q : GroundPower V K Q) (count : PartitionCount V C R K) :
    PreservedPower V C g K Q :=
  (hereditary_domain_17_9_4 d c hc hr h).preserved_power s q count

end IU1794.Extension.Internal.Ordinary.Total
end
