import IU11122BitBranches

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

theorem double_unique (cx : Cut V.toSets x) (cy : Cut V.toSets y) (cz : Cut V.toSets z)
    (ax : Add V.toSets x x z) (ay : Add V.toSets y y z) : x = y := by
  apply small_eq cx cy 2 2
  intro m hm
  have est {a b c : N V} (l : a+a ≤ c+1) (r : c ≤ b+b+2) : a ≤ b+2 := by
    apply le_of_not_gt
    intro h
    have k := add_lt_add h h
    have u : a+a ≤ (b+2)+(b+2) := calc
      _ ≤ c+1 := l
      _ ≤ (b+b+2)+1 := add_le_add_left r 1
      _ ≤ (b+b+2)+1+1 := (plus_incr _ N.one_pos).le
      _ = _ := by ring
    exact k.not_ge u
  have a := sum_grid cx cx cz ax hm
  have b := sum_grid cy cy cz ay hm
  exact ⟨est a.1 b.2,est b.1 a.2⟩

theorem half_mass (cx : Cut V.toSets x) (ad : Add V.toSets x x y)
    (hd : 0 < D₀) (w : Weight 1 D₀ y) :
    Weight 1 (D₀+D₀) x := by
  obtain ⟨z,hz⟩ := low_set 1 (D₀+D₀)
  have hw := (weight_scale hd (double_pos N.one_pos)).mpr w
  rw [one_mul,mul_add,mul_one] at hw
  have eq := double_unique cx (weight_cut (double_pos hd) hz) (weight_cut hd w)
    ad (weight_add (double_pos hd) hz hz hw)
  exact eq.symm ▸ hz

variable (fair : FairProduct V.toSets V.one j x b μ)
include fair

theorem equal_branches (mu : V.mem u x) (mv : V.mem v x) (mn : V.mem n V.omega)
    (bu : Branch V x u n e) (bv : Branch V x v n t) : V.app μ e = V.app μ t := by
  obtain ⟨s,pr⟩ := V.cartesian V.one n
  obtain ⟨a,ma,h⟩ := branch_cylinder fair mu mn pr
  obtain ⟨c,mc,k⟩ := branch_cylinder fair mv mn pr
  exact fair.2.2.2.2 _ _ _ _ _ (branch_fin fair mn pr) ma mc ((h _).mp bu) ((k _).mp bv)

theorem branch_split (mu : V.mem u x) (mn : V.mem n V.omega)
    (be : Branch V x u n e) (bt : Branch V x u (V.succ n) t) (mt : V.mem t b) :
    Add V.toSets (V.app μ t) (V.app μ t) (V.app μ e) := by
  have opp : ∃ v, V.mem v x ∧ Match2 V v u n ∧ (Dig V v n ↔ ¬ Dig V u n) := by
    by_cases h : Dig V u n
    · obtain ⟨v,mv,p,q⟩ := splice fair mu n false
      exact ⟨v,mv,p,iff_of_false (fun a => Bool.false_ne_true ((q _ mn (not_self V _)).mp a)) (not_not.mpr h)⟩
    obtain ⟨v,mv,p,q⟩ := splice fair mu n true
    exact ⟨v,mv,p,iff_of_true ((q _ mn (not_self V _)).mpr rfl) h⟩
  obtain ⟨v,mv,k,r⟩ := opp
  obtain ⟨s,ms,bs⟩ := branch_event fair mv (V.laws.infinity.1.2 _ mn)
  have eq (w) : Match2 V w v n ↔ Match2 V w u n :=
    ⟨fun h i mi => (h i mi).trans (k i mi), fun h i mi => (h i mi).trans (k i mi).symm⟩
  have ad : Add V.toSets (V.app μ t) (V.app μ s) (V.app μ e) := by
    refine fair.2.2.2.1.2.2.2.2.2.1 t s e mt ms ?_ ?_
    · intro w
      rw [bt w,bs w,match_next,match_next,r]; tauto
    intro w
    rw [be w,bt w,bs w,match_next,match_next,r,eq]; tauto
  rw [equal_branches fair mv mu (V.laws.infinity.1.2 _ mn) bs bt] at ad
  exact ad

theorem branch_weight (hd : Dyadic V d) (mu : V.mem u x) (i : N V)
    (me : V.mem e b) (br : Branch V x u i.val e) : Weight 1 (hd.width i) (V.app μ e) := by
  let pred (n : V.obj) := ∀ t, V.mem t b → Branch V x u n t →
    ∃ a w, V.atPair d n a ∧ V.atPair μ t w ∧ ∀ q, V.mem q w ↔ Low V V.one a q
  have ind := V.induct (push b (push x (push u (push d (push μ (V.env V.one)))))) (fun z =>
    ∀ t, V.mem t (z 1) → Branch V (z 2) (z 3) (z 0) t →
      ∃ a w, V.atPair (z 4) (z 0) a ∧ V.atPair (z 5) t w ∧
        ∀ q, V.mem q w ↔ Low V (z 6) a q) (by
    repeat' first | apply dBranch | apply dLow | apply D.atPair | apply D.both | apply D.every |
      apply D.some | apply D.imp | apply D.iff | apply D.atom)
  have pr := fair.2.2.2.1
  obtain ⟨_,mg⟩ := pr.2.1
  have test (n : N V) : pred n.val ↔ ∀ t, V.mem t b → Branch V x u n.val t →
      Weight 1 (hd.width n) (V.app μ t) := by
    constructor
    · intro h t mt bt
      obtain ⟨_,_,ha,hw,eq⟩ := h _ mt bt
      rw [← map_at hd.map ha,← map_at mg hw] at eq
      exact eq
    exact fun h t mt bt => ⟨_,_,(hd.map.2 _ n.num).2,(mg.2 _ mt).2,h t mt bt⟩
  have alln : ∀ n, V.mem n V.omega → pred n := by
    apply ind
    · apply (test 0).mpr
      intro t _ bt
      have eq : t = x := V.laws.ext _ _ fun v =>
        (bt v).trans (and_iff_left (fun _ h => (V.laws.empty_spec _ h).elim))
      rw [eq,hd.start]
      exact pr.2.2.2.2.1
    intro n mn ih
    let a : N V := ⟨n,mn⟩
    have eq : V.succ n = (a+1).val := (next_val a).symm
    rw [eq]
    apply (test (a+1)).mpr
    intro t mt bt
    obtain ⟨s,ms,bs⟩ := branch_event fair mu mn
    rw [next_val] at bt
    rw [hd.step]
    exact half_mass (pr.2.2.1 _ mt) (branch_split fair mu mn bs bt mt)
      (hd.pos a) ((test a).mp ih _ ms bs)
  exact (test i).mp (alln _ i.num) e me br

end
end IU11122
