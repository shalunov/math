import SmallProducts1794

/-! Preservation at the singular cardinal, using only internal comparisons
in the given ground and its ordinary hereditary-name extension. -/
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

theorem Decision.cover (o : OrderCode C R k) (h : Decision J K g t f k)
    (sur : ∀ y ∈ K, ∃ x ∈ J, pairSet x y ∈ f) (y) (hy : y ∈ K) : AllPossible C J t y := by
  obtain ⟨x,hx,he⟩ := sur y hy
  obtain ⟨p,_,m⟩ := (h.read _ hx _ hy).mp he
  exact ⟨_,hx,_,o.inside p,m⟩

theorem Context.initial_kappa (l : Context V C R g e k) (c : Collection V)
    (hk : K ∈ V) (ord : OrdinalDomain K) (init : SetInitial V K)
    (lim : StrongLimitCode V K) (hm : M ∈ K) (co : Cofinal V M K)
    (count : PartitionCount V C R K) : SetInitial (byNames V C g) K := by
  obtain ⟨D,E,u⟩ := (catalogue_iff hk).mp count
  have mv := l.d.trans hk hm
  have om := ord.element hm
  have old := PSet.subset_iff.mp (old_included l.d c l.c l.gen)
  obtain ⟨L,hl,_,lin⟩ := l.d.ordinal_order hk ord
  obtain ⟨T,H,pool⟩ := l.d.rank_pool hk mv
  intro J hj le
  have jv := l.d.trans hk hj
  obtain ⟨f,hf,fn,s⟩ := l.total_cover (old hk) (old jv) hm le
  obtain ⟨t,ht,h⟩ := l.decision c jv hk hm hf fn
  obtain ⟨A,ha,cart⟩ := l.d.product jv mv
  obtain ⟨W,hw,w,b⟩ := l.d.uniform l.c hk jv mv om ht pool hl lin ha cart
    (l.short_row u ord init mv om co pool hl lin jv ht h)
  have sub : K ⊆ W := PSet.subset_iff.mpr fun y hy => (w _).mpr ⟨hy,h.cover l.o s y hy⟩
  obtain ⟨i,hi,ai⟩ := l.d.short_product ord hk lim hj hm ha cart
  exact init _ hi (l.d.compose hk ha (l.d.trans hk hi)
    (l.d.compose hk hw ha (l.d.inclusion hk hw sub) b) ai)

end IU1794.Extension.Internal.Ordinary.Total
end
