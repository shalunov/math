import LevelMatrix1794

/-! Preservation at every old uncountable initial ordinal, including all the old alephs up to the bound used in the fixed example. -/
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

set_option maxHeartbeats 1400000 in
theorem CohenBits.preserve (c : CohenBits V K omegaCode H k v w)
    (p : Producer V C R g (regular (Add κ)) k) (hk : K ∈ V)
    (hd : D ∈ V) (ord : OrdinalDomain D) (ho : omegaCode ∈ D) (init : SetInitial V D) :
    SetInitial (byNames V C g) D := by
  intro J hj le
  have l := p.context
  have d := l.d
  have ov := d.trans hd ho
  have jv := d.trans hd hj
  have old := PSet.subset_iff.mp p.old
  obtain ⟨f,hf,fn,s⟩ := l.total_cover (old hd) (old jv) ho le
  obtain ⟨t,ht,h⟩ := l.decision p.collection jv hd ho hf fn
  obtain ⟨T,_,N,u⟩ := d.level_pool ov hk
  obtain ⟨E,he,pr⟩ := d.product jv ov
  obtain ⟨G,hg,r⟩ := c.level_matrix d hk ov l.c jv hd ht u he
  obtain ⟨L,hl,_,lin⟩ := d.ordinal_order hd ord
  obtain ⟨_,B,pool⟩ := d.rank_pool hd ov
  obtain ⟨A,ha,cart⟩ := d.product he ov
  have hc := l.c
  have rows (z) (hz : z ∈ E) : ∃ Y ∈ V, PossibleRow C D G z Y ∧
      ∃ i ∈ omegaCode, ∀ y ∈ Y, ∃ j ∈ i, Ranks Y L omegaCode B y j := by
    have zv := d.trans he hz
    have fm : Formula V (fun y => ∃ a ∈ C, tag3 z y a ∈ G) := by unfold tag3; ground_formula
    obtain ⟨Y,hy,m⟩ := d.sep hd _ fm
    have sub : Y ⊆ D := PSet.subset_iff.mpr fun _ h' => ((m _).mp h').1
    obtain ⟨_,a⟩ := pool.maximal d ov hy sub hl
    refine ⟨_,hy,⟨fun _ h' => PSet.subset_iff.mp sub h',fun _ h' => (m _).trans
      (and_iff_right h')⟩,a.shrink (lin.restrict sub) omega_ord ?_⟩
    obtain ⟨_,hj',_,hn,e⟩ := (pr _).mp hz
    apply c.finite_row u l.o h hj' hn
    intro y hy'
    obtain ⟨yd,v'⟩ := (m _).mp hy'
    obtain ⟨_,_,_,_,e',m'⟩ := (r _ hz _ yd).mp v'
    obtain ⟨ej,en⟩ := groundPair_inj (e'.symm.trans e)
    refine ⟨yd,?_⟩
    simpa only [AtLevel,Level,SingleOn,tag3,PSet.Mem.congr_right en,
      PSet.Mem.congr_left (pairSet_congr (pairSet_congr ej (.refl _)) (.refl _))] using m'
  obtain ⟨U,hu,m,b⟩ := d.uniform hc hd he ov omega_ord hg pool hl lin ha cart rows
  have sub : D ⊆ U := PSet.subset_iff.mpr (by
    intro y hy
    obtain ⟨_,hj',e⟩ := s _ hy
    obtain ⟨q,_,a⟩ := (h.read _ hj' _ hy).mp e
    obtain ⟨n,hn,lv⟩ := c.on_level d hk ov u q
    have m' := (pr _).mpr ⟨_,hj',_,hn,.refl _⟩
    exact (m _).mpr ⟨hy,_,m',(r _ m' _ hy).mpr ⟨_,hj',_,hn,.refl _,_,l.o.inside q,lv,a⟩⟩)
  exact (d.natural_factors hd ord ho hj he pr ha cart).not_cover d hd init ha
    (d.compose hd hu ha (d.inclusion hd hu sub) b)

end IU1794.Extension.Internal.Ordinary.Total
end
