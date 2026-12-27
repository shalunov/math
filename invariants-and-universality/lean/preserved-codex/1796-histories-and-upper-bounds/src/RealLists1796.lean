import BanachLists1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R S A : M.obj}

theorem signed_card (Q : M.obj) (small : M.AtMost R M.K) :
    ∃ S, SignedLine M Q R S ∧ M.AtMost S M.K := by
  obtain ⟨T,t⟩ := M.cartesian M.omega R
  obtain ⟨S,s⟩ := M.cut T (push M.empty (push M.one (push Q (M.env R))))
    (fun w => (∃ a, M.mem a (w 4) ∧ w 0 = M.ordered (w 1) a) ∨
      (∃ a, M.mem a (w 4) ∧ a ≠ w 3 ∧ w 0 = M.ordered (w 2) a)) (by sets16410)
  refine ⟨S,fun z => ⟨fun p => ((s z).mp p).2,fun p => (s z).mpr ⟨?_,p⟩⟩,
    ZFCModel.trans (sub_bound (fun _ h => ((s _).mp h).1))
      (prod_size M.laws.K_spec.1 t (omega_below M).le small)⟩
  rcases p with ⟨a,ha,rfl⟩|⟨a,ha,_,rfl⟩
  · exact prod_hit t M.laws.infinity.1.1 ha
  · exact prod_hit t (M.laws.infinity.1.2 _ M.laws.infinity.1.1) ha

def BanachLists (M : ZFCModel.{0}) :=
  ∃ s : ScalarSystem M, ∃ S A f m L half two T U,
    Fractions M s.Q ∧ M.AtMost s.R M.K ∧ M.AtMost S M.K ∧ RealLine s S f m L ∧
    FieldLaws M S f m (M.ordered M.empty s.Q) (M.ordered M.empty s.w) ∧
    OrderedLaws M S f m L (M.ordered M.empty s.Q) ∧ SupremumProperty M S L ∧
    AbsoluteGraph s S f L A ∧ M.mem half S ∧ M.mem two S ∧
    joinVal M f half half = M.ordered M.empty s.w ∧
    joinVal M f (M.ordered M.empty s.w) (M.ordered M.empty s.w) = two ∧
    RowPowers M s.Q T U ∧
    ∀ p, M.mem p S → M.atPair L two p → p ≠ two →
      ∃ P, p = M.ordered M.empty (M.app A p) ∧
        Exponent M s.Q s.R T U (M.app A p) s.f P ∧
        ∃ Y, M.AtMost Y (M.power M.K) ∧ BanachList s S A f m P half Y

/-- At continuum K use complete copies on ordinal carriers. No GCH or
    counting of ambient analytic objects is used. -/
theorem banach_lists (cont : M.Equinum (M.power M.omega) M.K) : BanachLists M := by
  obtain ⟨Q,q,size⟩ := fractions M
  obtain ⟨R,r⟩ := upper_line q
  have small : M.AtMost R M.K := ZFCModel.trans
    (sub_bound (fun x h => (M.laws.power_spec _ _).mpr ((r x).mp h).sub))
    (ZFCModel.trans (power_mono size) (small_of_equinum cont))
  obtain ⟨⟨_,ad⟩,⟨_,mu⟩⟩ := frac_ops q
  obtain ⟨f,plus⟩ := real_graph q r ad radius_sum_exists
  obtain ⟨g,times⟩ := real_graph q r mu times_exists
  obtain ⟨S,l,ss⟩ := signed_card Q small
  obtain ⟨A,ab⟩ := l.absolute
  obtain ⟨w,hw,wr⟩ := principal q (unitRadius M)
  obtain ⟨h,hh,hr⟩ := principal q (reciprocal (twoRadius M))
  obtain ⟨t,ht,tr⟩ := principal q (twoRadius M)
  obtain ⟨T,U,rows⟩ := powers q
  have hv := (r _).mpr hh
  have tv := (r _).mpr ht
  have c : Coefficients M Q R f g w := ⟨r,plus,times,(r _).mpr hw,wr⟩
  let s : ScalarSystem M := ⟨Q,R,f,g,w,c⟩
  let u : MagnitudeCut s := ⟨h,hv⟩
  let v : MagnitudeCut s := ⟨t,tv⟩
  obtain ⟨F,J,L,o⟩ := real_line s l
  obtain ⟨two,half⟩ := Principal.constants (u := u) (v := v) ⟨q,rows⟩ hr tr
  have unit : positiveCode (1 : MagnitudeCut s) = M.ordered M.empty s.w := by
    unfold positiveCode
    rw [MagnitudeCut.one_obj]
  have fld := o.field
  rw [unit] at fld
  refine ⟨s,S,A,F,J,L,positiveCode u,positiveCode v,T,U,q,small,ss,o,fld,o.ordered,o.complete,
    o.absolute ab,(positive_rep u).mem l,(positive_rep v).mem l,?_,?_,rows,?_⟩
  · rw [o.pos_add,half,unit]
  · rw [← unit,o.pos_add,two]
  intro p hp he hn
  obtain ⟨y,k,n,d⟩ := o.exponent ab v hp he hn
  have a := (above_two_iff q ht tr ((r _).mp y)).mpr ⟨k,n⟩
  obtain ⟨P,m,i⟩ := power_graph q rows r y a
  have e : Exponent M Q R T U (M.app A p) f P := ⟨q,r,rows,y,a,plus,m,i⟩
  exact ⟨P,d,e,banach_list (continuum_power M cont) o ab small hv e⟩

end IU1796.History
