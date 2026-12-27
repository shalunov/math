import IU11122Rounding
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {W U H T : V.obj}

def Normalized (V : ZFCModel.{0}) (x : V.obj) :=
  Cut V.toSets x ∧ x ≠ V.empty ∧ ∃ o, UnitOne V.toSets o ∧ LT V.toSets x o

theorem normalized_interval (int : Interval V.toSets i) (xi : V.mem x i) : Normalized V x := by
  obtain ⟨o,one,spec⟩ := int
  obtain ⟨cx,ne,lt⟩ := (spec _).mp xi
  exact ⟨cx,ne,o,one,lt⟩

theorem strict_cross (cx : Cut V.toSets x) (hb : 0 < B) (hd : 0 < D)
    (h : V.mem (frac A B) x) (n : ¬ V.mem (frac C D) x) (cp : 0 < C) :
    A*D < C*B := by
  obtain ⟨_,r,mr,l⟩ := cx.2.1 _ h
  obtain ⟨u,v,_,vp,rfl⟩ := read_pos (cx.2.1 _ mr).1
  by_contra no
  have sub : C*B ≤ A*D := le_of_not_gt no
  have lt := (frac_lt hb vp).mp l
  apply n
  refine cx.2.2 _ _ (positive cp hd) mr ((frac_lt hd vp).mpr ?_)
  apply (times_iff hb).mp
  calc
    _ = C*B*v := by ring
    _ ≤ A*D*v := mul_le_mul_of_nonneg_right sub vp.le
    _ = A*v*D := by ring
    _ < u*B*D := times_lt lt hd
    _ = _ := by ring

theorem repeated_threshold (cx : Cut V.toSets x)
    (ap : 0 < A) (bp : 0 < B) (cp : 0 < C) (dp : 0 < D) (eq : A*D = C*B) :
    V.mem (frac A B) x ↔ V.mem (frac C D) x :=
  ⟨fun h => Classical.byContradiction fun n => (strict_cross cx bp dp h n cp).ne eq,
    fun h => Classical.byContradiction fun n => (strict_cross cx dp bp h n ap).ne eq.symm⟩

theorem grid_below_one (norm : Normalized V x) (hm : 0 < M) : idx V x M < M := by
  obtain ⟨cx,_,o,one,sub,_⟩ := norm
  rcases below_grid cx hm with eq|h
  · rwa [eq]
  have lt : RatLT V.toSets (frac (idx V x M) M) (frac 1 1) := ((one _).mp (sub _ h)).2
  simpa using (frac_lt hm N.one_pos).mp lt

theorem round_grid {F : V.obj} (norm : Normalized V x) (hm : 0 < M)
    (correct : ∀ i : N V, 0 < i → i < M → (Hit V F u T i.val ↔ V.mem (frac i M) x)) :
    Round V F u T M.val (idx V x M).val := by
  have lt := grid_below_one norm hm
  refine ⟨N.lt.mp lt,?_,?_⟩
  · by_cases e : idx V x M = 0
    · exact .inl (congrArg N.val e)
    have ip : 0 < idx V x M := (N.nonneg _).lt_of_ne (Ne.symm e)
    exact .inr ((correct _ ip lt).mpr ((below_grid norm.1 hm).resolve_left e))
  intro i hi hit l
  let k : N V := ⟨i,V.omega_ord.1 _ M.num i hi⟩
  have ik : idx V x M < k := N.lt.mpr l
  exact ik.not_ge (below_max norm.1 hm ((correct k ((N.nonneg _).trans_lt ik)
    (N.lt.mpr hi)).mp hit))

/-- Membership of a lower-cut rational is equivalent to eventually
being strictly below the output. At an excluded boundary, the outputs
are eventually strictly smaller. -/
def CutLimit (V : ZFCModel.{0}) (W x : V.obj) :=
  (∀ q, V.mem q x ↔ PosRat V.toSets q ∧ ∃ i, V.mem i V.omega ∧
    ∀ n, V.mem n V.omega → ¬ V.mem n i → RatLT V.toSets q (V.app W n)) ∧
  ∀ q, PosRat V.toSets q → ¬ V.mem q x → ∃ i, V.mem i V.omega ∧
    ∀ n, V.mem n V.omega → ¬ V.mem n i → RatLT V.toSets (V.app W n) q

def GridRead (V : ZFCModel.{0}) (W x d : V.obj) :=
  ∃ i, V.mem i V.omega ∧ ∀ n, V.mem n V.omega → ¬ V.mem n i →
    ∃ a, Grid V x (V.app d n) a ∧ V.app W n = V.ordered a (V.app d n)

theorem mesh_above (cx : Cut V.toSets x) (hb : 0 < B) (hd : 0 < D)
    (lt : A*D < C*B) (hc : V.mem (frac C D) x) (large : D*B < M) :
    A*M < idx V x M*B := by
  have hm := (N.nonneg _).trans_lt large
  have bnd := fraction_bound cx hd hm hc
  apply (times_iff hd).mp
  by_contra no
  have le := le_of_not_gt no
  have bad : A*D*M + M ≤ A*D*M + D*B := by
    calc
      _ = (A*D+1)*M := by ring
      _ ≤ C*B*M := mul_le_mul_of_nonneg_right (step_le.mpr lt) hm.le
      _ = C*M*B := by ring
      _ ≤ (idx V x M+1)*D*B := mul_le_mul_of_nonneg_right bnd hb.le
      _ = idx V x M*B*D + D*B := by ring
      _ ≤ A*M*D + D*B := add_le_add_left le _
      _ = _ := by ring
  exact (plus_strict large _).not_ge bad

theorem grid_limit (cx : Cut V.toSets x) (dy : Dyadic V d) (read : GridRead V W x d) :
    CutLimit V W x := by
  obtain ⟨i,hi,ev⟩ := read
  let I : N V := ⟨i,hi⟩
  have eq (n : N V) (hn : I ≤ n) :
      V.app W n.val = frac (idx V x (dy.width n)) (dy.width n) := by
    obtain ⟨a,ga,e⟩ := ev n.val n.num (fun h => hn.not_gt (N.lt.mpr h))
    let k : N V := ⟨a,ga.1⟩
    rw [← grid_eq (A := k) cx (dy.pos n) ga]
    exact e
  constructor
  · intro q
    constructor
    · intro h
      obtain ⟨hp,r,mr,lt⟩ := cx.2.1 _ h
      obtain ⟨A,B,_,bp,rfl⟩ := read_pos hp
      obtain ⟨C,D,_,dp,rfl⟩ := read_pos (cx.2.1 _ mr).1
      let K := max I (D*B)
      refine ⟨hp,K.val,K.num,?_⟩
      intro n hn l
      let J : N V := ⟨n,hn⟩
      have kj : K ≤ J := le_of_not_gt (fun h => l (N.lt.mp h))
      change RatLT V.toSets (frac A B) (V.app W J.val)
      rw [eq J ((le_max_left _ _).trans kj)]
      exact (frac_lt bp (dy.pos J)).mpr (mesh_above cx bp dp ((frac_lt bp dp).mp lt) mr
        (((le_max_right _ _).trans kj).trans_lt (dy.growth J)))
    · rintro ⟨hp,v,hv,lt⟩
      let K : N V := ⟨v,hv⟩
      let J := max I K
      have l := lt _ J.num (fun h => (le_max_right I K).not_gt (N.lt.mpr h))
      rw [eq J (le_max_left _ _)] at l
      obtain ⟨A,B,ap,bp,rfl⟩ := read_pos hp
      exact fraction_lower cx ap bp (dy.pos J) ((frac_lt bp (dy.pos J)).mp l)
  intro q hp no
  obtain ⟨A,B,ap,bp,rfl⟩ := read_pos hp
  refine ⟨i,hi,?_⟩
  intro n hn l
  let J : N V := ⟨n,hn⟩
  change RatLT V.toSets (V.app W J.val) (frac A B)
  rw [eq J (le_of_not_gt (fun h => l (N.lt.mp h)))]
  apply (frac_lt (dy.pos J) bp).mpr
  rcases below_grid cx (dy.pos J) with e|h
  · rw [e,zero_mul]
    exact times_pos ap (dy.pos J)
  exact strict_cross cx (dy.pos J) bp h no ap

end
end IU11122
