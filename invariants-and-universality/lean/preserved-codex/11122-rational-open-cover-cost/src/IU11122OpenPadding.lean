import IU11122OpenUnitSegment

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t y u v w z p q r s l i n : V.obj}
variable {A B C U K L R H Q E G T X : V.obj}

theorem first_then_constant (ma : V.mem u T) (mb : V.mem v T) :
    ∃ f, V.Map f V.omega T ∧ V.app f V.empty = u ∧
      ∀ n, V.mem n V.omega → n ≠ V.empty → V.app f n = v := by
  obtain ⟨R,hR⟩ := V.relate V.omega T (push u (push v (V.env V.empty)))
    (fun z => (z 0 = z 4 → z 1 = z 2) ∧ (z 0 ≠ z 4 → z 1 = z 3)) (by int16410)
  obtain ⟨f,m,rule⟩ := select hR (by
    intro n _
    by_cases h : n = V.empty
    · exact ⟨u,ma,fun _ => rfl,fun ne => (ne h).elim⟩
    exact ⟨v,mb,fun eq => (h eq).elim,fun _ => rfl⟩)
  exact ⟨f,m,(rule _ V.laws.infinity.1.1).1 rfl,fun n mn => (rule n mn).2⟩

/-- A code list with exactly one interval. All other decoded events
are literally empty. The charge graph is zero at zero and identically
the full binary mass after that, at every internal index. -/
def OneInterval (V : ZFCModel.{0}) (K H c ν A o p E s : V.obj) :=
  OpenCover V K H c A p E ∧ Totals V ν E s ∧
  V.app p V.empty = wideCode V ∧ V.app E V.empty = V.app H (wideCode V) ∧
  V.app s V.empty = V.empty ∧
  ∀ n, V.mem n V.omega → n ≠ V.empty →
    V.app p n = openPad V ∧ V.app E n = V.empty ∧ V.app s n = o

theorem padded_unit_cover (P : BinaryPushforward V j x b μ d S c F ν)
    (book : OpenBook V S c K H) (seg : UnitSegment V S U) (sub : V.sub A U) :
    ∃ p E s, OneInterval V K H c ν A (V.app μ x) p E s ∧
      UnitOne V.toSets (V.app μ x) := by
  obtain ⟨_,cov,_,full,unit⟩ := wide_price P book seg
  obtain ⟨p,mp,p0,ps⟩ := first_then_constant (wide_mem book.1) (pad_mem book.1)
  obtain ⟨E,ls,dec⟩ := make_event_list book mp
  have e0 := ls.2.2 _ V.laws.infinity.1.1
  rw [p0] at e0
  have es (n) (mn : V.mem n V.omega) (ne : n ≠ V.empty) : V.app E n = V.empty := by
    have h := dec n mn
    rw [ps _ mn ne] at h
    exact decode_pad_iff.mp h
  have cover : OpenCover V K H c A p E := by
    refine ⟨ls,fun y my => ⟨_,V.laws.infinity.1.1,?_⟩⟩
    rw [e0]
    exact cov _ (sub _ my)
  obtain ⟨T,cuts⟩ := all_cuts V
  have pr := P.product.2.2.2.1
  have co := pr.2.2.1 x pr.1.2.1
  obtain ⟨s,ms,s0,ss⟩ := first_then_constant ((cuts _).mpr (zero_cut V)) ((cuts _).mpr co)
  have tot : Totals V ν E s := by
    refine ⟨⟨_,ms⟩,s0,?_⟩
    intro n mn
    refine ⟨(cuts _).mp (ms.2 n mn).1,?_⟩
    rw [ss _ (V.laws.infinity.1.2 _ mn) (V.succ_ne n)]
    by_cases h : n = V.empty
    · subst n
      exact .inl ⟨s0,by rw [e0,full]⟩
    exact .inr (.inl ⟨by rw [es n mn h]; exact P.prob.2.2.2.1,ss n mn h⟩)
  exact ⟨p,E,s,⟨cover,tot,p0,e0,s0,fun n mn ne =>
    ⟨ps _ mn ne,es _ mn ne,ss _ mn ne⟩⟩,unit⟩

theorem open_price_bound (P : BinaryPushforward V j x b μ d S c F ν)
    (book : OpenBook V S c K H) (seg : UnitSegment V S U)
    (sub : V.sub A U) (cost : OpenPrice V K H c ν A t) : V.sub t (V.app μ x) := by
  obtain ⟨p,E,s,one,_⟩ := padded_unit_cover P book seg sub
  intro q m
  obtain ⟨pq,r,_,lt,all⟩ := (cost q).mp m
  obtain ⟨n,mn,mr⟩ := all p E s one.1 one.2.1
  obtain ⟨_,_,_,_,s0,ss⟩ := one
  have ne : n ≠ V.empty := by
    intro eq
    rw [eq,s0] at mr
    exact V.laws.empty_spec _ mr
  rw [(ss n mn ne).2.2] at mr
  have pr := P.product.2.2.2.1
  exact (pr.2.2.1 x pr.1.2.1).2.2 q r pq mr lt

end
end IU11122
