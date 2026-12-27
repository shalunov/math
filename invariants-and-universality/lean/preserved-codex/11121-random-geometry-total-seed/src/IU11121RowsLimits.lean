import IU11121RowsPlaneMap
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


theorem fraction_cap (ha : 0 < α) (hb : 0 < β)
    (cx : Cut V.toSets x) (wt : Weight α β t) (no : ¬ V.mem (frac α β) x) : V.sub x t := by
  intro q m
  obtain ⟨pq,r,mr,lt⟩ := cx.2.1 _ m
  refine (wt q).mpr ⟨pq,?_⟩
  obtain ⟨a,b,_,pb,rfl⟩ := read_pos pq
  obtain ⟨c,d,_,pd,rfl⟩ := read_pos (cx.2.1 _ mr).1
  apply (frac_lt pb hb).mpr
  by_contra bad
  have le := le_of_not_gt bad
  apply no
  apply cx.2.2 _ _ (positive ha hb) mr
  apply (frac_lt hb pd).mpr
  apply (times_iff pb).mp
  calc
    _ = α*b*d := by ring
    _ ≤ a*β*d := mul_le_mul_of_nonneg_right le pd.le
    _ = a*d*β := by ring
    _ < c*b*β := times_lt ((frac_lt pb pd).mp lt) hb
    _ = _ := by ring

theorem plane_fraction (law : Law V i b μ p d ρ) (ha : 0 < α) (gap : α < β) :
    ∃ a, V.mem a d ∧ Weight α β (V.app ρ a) := by
  obtain ⟨o,uo,int⟩ := law.1.1.1
  have pr := law.1.2.1
  have eq := V.laws.ext o (V.app μ i) (fun z => (uo z).trans (pr.2.2.2.2.1 z).symm)
  subst o
  have hb := ha.trans gap
  have m : V.mem (frac α β) (V.app μ i) :=
    (uo _).mpr ⟨positive ha hb,(frac_lt (C := 1) hb N.one_pos).mpr (by simpa using gap)⟩
  obtain ⟨t,wt⟩ := low_set α β
  obtain ⟨mt,_⟩ := weight_in int (pr.2.2.1 _ pr.1.2.1) ha hb m wt
  obtain ⟨a,ray⟩ := ray_at V i t
  obtain ⟨e,me,_,eq⟩ := law_second law (law.1.1.2.2.1 a ⟨t,mt,ray⟩)
  exact ⟨e,me,by rw [eq,law.1.2.2 _ _ mt ray];exact wt⟩

theorem gap_next (a : N V) : 1 < a+1+1 := by
  have pos : 0 < a+1 := (N.nonneg a).trans_lt (plus_incr _ N.one_pos)
  rw [add_comm (a+1)]
  exact plus_incr _ pos

theorem thin_planes (law : Law V i b μ p d ρ) :
    ∃ D, V.Map D V.omega d ∧ ∀ m : N V, Weight 1 (m+1+1) (V.app ρ (V.app D m.val)) := by
  obtain ⟨_,mr⟩ := law.2.2.1.2.1
  obtain ⟨T,hT⟩ := V.relate V.omega d (push ρ (V.env V.one))
    (fun z => ∃ v n, V.atPair (z 2) (z 1) v ∧ n = V.succ (V.succ (z 0)) ∧
      ∀ q, V.mem q v ↔ Low V (z 3) n q)
    (by repeat' first | apply dLow | apply D.some | apply D.atPair | apply D.both | apply D.every | apply D.iff | apply D.atom | apply lifteq | apply tSucc | apply tIndex)
  obtain ⟨D,mD,ev⟩ := select hT (by
    intro j mj
    let u : N V := ⟨j,mj⟩
    obtain ⟨a,ma,wt⟩ := plane_fraction law N.one_pos (gap_next u)
    refine ⟨a,ma,_,(u+1+1).val,(mr.2 _ ma).2,?_,wt⟩
    rw [next_val,next_val]
    rfl)
  refine ⟨D,mD,?_⟩
  intro m
  obtain ⟨v,n,e,eq,h⟩ := ev m.val m.num
  change V.atPair ρ (V.app D m.val) v at e
  change n = V.succ (V.succ m.val) at eq
  unfold Weight
  rw [map_at mr e,next_val,next_val,← eq]
  exact h

theorem vanishing (wt : ∀ m : N V, Weight 1 (m+1+1) (V.app ρ (V.app D m.val))) (z : V.obj) :
    ∃ j, V.mem j V.omega ∧ ¬ V.mem z (V.app ρ (V.app D j)) := by
  by_cases pos : PosRat V.toSets z
  · obtain ⟨a,b,pa,pb,rfl⟩ := read_pos pos
    refine ⟨b.val,b.num,fun m => ?_⟩
    have h := (frac_lt pb (N.one_pos.trans (gap_next b))).mp (((wt b) _).mp m).2
    rw [one_mul] at h
    have inc := (plus_incr b N.one_pos).trans (plus_incr _ N.one_pos)
    exact h.not_ge (inc.le.trans (by simpa using mul_le_mul_of_nonneg_right (ge_one pa) (N.nonneg (b+1+1))))
  exact ⟨_,V.laws.infinity.1.1,fun h => pos (((wt 0) _).mp h).1⟩

end
end IU11121.Spectra.FreshRows
