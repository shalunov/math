import IU11121RowsLift
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem weight_in (int : ∀ t, V.mem t i ↔ Cut V.toSets t ∧ t ≠ V.empty ∧ LT V.toSets t o)
    (co : Cut V.toSets o) (ha : 0 < α) (hb : 0 < β)
    (m : V.mem (frac α β) o) (wt : Weight α β t) :
    V.mem t i ∧ ¬ V.mem (frac α β) t := by
  have no : ¬ V.mem (frac α β) t := fun e =>
    (lt_irrefl _ ((frac_lt (A := α) (C := α) hb hb).mp ((wt _).mp e).2))
  refine ⟨(int _).mpr ⟨weight_cut hb wt,weight_pos ha hb wt,?_,fun eq => no (eq.symm ▸ m)⟩,no⟩
  exact fun r h => co.2.2 _ _ ((wt _).mp h).1 m ((wt _).mp h).2

theorem rejected_mass (lb : Leb V.toSets i b μ) (me : V.mem e b)
    (spec : ∀ x, V.mem x e ↔ V.mem x i ∧ ¬ V.mem q x) (r : V.obj) :
    V.mem r (V.app μ e) ↔ V.mem r (V.app μ i) ∧
      (V.mem q (V.app μ i) → RatLT V.toSets r q) := by
  obtain ⟨o,uo,int⟩ := lb.1.1
  have pr := lb.2.1
  have unit := pr.2.2.2.2.1
  have eq : o = V.app μ i := V.laws.ext _ _ fun z => (uo z).trans (unit z).symm
  subst o
  have co := pr.2.2.1 _ pr.1.2.1
  have sub := IU11122.measure_mono pr me pr.1.2.1 (fun z h => ((spec _).mp h).1)
  constructor
  · intro m
    refine ⟨sub _ m,?_⟩
    intro mq
    obtain ⟨prat,s,ms,lt⟩ := (pr.2.2.1 _ me).2.1 _ m
    obtain ⟨a,b,ha,hb,rfl⟩ := read_pos prat
    obtain ⟨c,d,hc,hd,rfl⟩ := read_pos (co.2.1 _ mq).1
    obtain ⟨u,v,hu,hv,rfl⟩ := read_pos (co.2.1 _ (sub _ ms)).1
    by_contra bad
    have le := le_of_not_gt (mt (frac_lt (A := a) (C := c) hb hd).mpr bad)
    have qs : RatLT V.toSets (frac c d) (frac u v) := by
      apply (frac_lt hd hv).mpr
      apply (times_iff hb).mp
      calc
        _ = c*b*v := by ring
        _ ≤ a*d*v := mul_le_mul_of_nonneg_right le hv.le
        _ = a*v*d := by ring
        _ < u*b*d := times_lt ((frac_lt hb hv).mp lt) hd
        _ = _ := by ring
    obtain ⟨t,wt⟩ := low_set u v
    obtain ⟨mt,no⟩ := weight_in int co hu hv (sub _ ms) wt
    have qt := (wt _).mpr ⟨positive hc hd,qs⟩
    obtain ⟨w,ray⟩ := ray_at V i t
    have mw := lb.1.2.2.1 w ⟨t,mt,ray⟩
    have ew : V.sub e w := by
      intro x h
      obtain ⟨mx,nx⟩ := (spec _).mp h
      have nsub := fun h : V.sub t x => nx (h _ qt)
      exact (ray _).mpr ⟨mx,(cut_total ((int _).mp mx).1 (weight_cut hv wt)).resolve_right nsub,
        fun eq => nx (eq.symm ▸ qt)⟩
    have mem := IU11122.measure_mono pr me mw ew _ ms
    rw [lb.2.2 _ _ mt ray] at mem
    exact no mem
  rintro ⟨mr,lt⟩
  by_cases mq : V.mem q (V.app μ i)
  · obtain ⟨c,d,hc,hd,rfl⟩ := read_pos (co.2.1 _ mq).1
    obtain ⟨t,wt⟩ := low_set c d
    obtain ⟨mt,no⟩ := weight_in int co hc hd mq wt
    obtain ⟨w,ray⟩ := ray_at V i t
    have mw := lb.1.2.2.1 w ⟨t,mt,ray⟩
    have we : V.sub w e := by
      intro x h
      obtain ⟨mx,xt,_⟩ := (ray _).mp h
      exact (spec _).mpr ⟨mx,fun h => no (xt _ h)⟩
    apply IU11122.measure_mono pr mw me we
    rw [lb.2.2 _ _ mt ray]
    exact (wt _).mpr ⟨(co.2.1 _ mr).1,lt mq⟩
  exact IU11122.measure_mono pr pr.1.2.1 me (fun x h => (spec _).mpr
    ⟨h,fun m => mq (((int _).mp h).2.2.1 _ m)⟩) _ mr

end
end IU11121.Spectra.FreshRows
