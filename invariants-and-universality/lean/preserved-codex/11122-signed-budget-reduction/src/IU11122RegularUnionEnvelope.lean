import IU11122SignedOpenBudgets

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}

theorem budgeted_event_union (pr : Probability V.toSets S c η)
    (mh : V.Map h V.omega c) (dy : Dyadic V d) (bd : Budgeted V η d h)
    (hm : 0 < M) (ini : ∀ n, V.mem n M.val → V.app h n = V.empty)
    (un : UnionSeq V.toSets h u) : Small V η u M.val := by
  obtain ⟨w,pref,read⟩ := measurable_prefixes pr.1 mh
  have small : Small V η u (dy.width M).val := by
    intro bad
    obtain ⟨n,mn,hit⟩ := (pr.2.2.2.2.2.2 w u pref.1 pref.increasing
      (pref.union mh un) _).mp bad
    refine finite_budget pr mh dy bd M.num mn (pref.1.2 _ mn).1 ?_ hit
    apply (segment_iff mh (V.omega_ord.1 _ mn)).mpr
    intro z
    rw [read _ mn]
    exact exists_congr fun i => and_congr_right fun _ =>
      ⟨fun mem => ⟨fun lt => V.laws.empty_spec z (ini i lt ▸ mem),mem⟩,And.right⟩
  have mu := pr.1.2.2.2 _ _ mh un
  intro bad
  exact small ((pr.2.2.1 _ mu).2.2 _ _ (positive N.one_pos (dy.pos M)) bad
    ((frac_lt (A := 1) (C := 1) (dy.pos M) hm).mpr (by simpa using dy.growth M)))

theorem outer_regular_union (pr : Probability V.toSets S c η)
    (mf : V.Map f V.omega c) (un : UnionSeq V.toSets f a)
    (reg : ∀ n, V.mem n V.omega → LineRegular V S c η (V.app f n)) (hm : 0 < M) :
    ∃ u w, V.mem u c ∧ OpenOnLine V S u ∧ V.sub a u ∧ V.mem w c ∧ Small V η w M.val ∧
       ∀ z, V.mem z u → ¬ V.mem z a → V.mem z w := by
  obtain ⟨d,dy⟩ := make_dyadic V
  obtain ⟨g,h,mg,mh,rows⟩ := open_budget_rows pr mf reg dy M
  obtain ⟨bd,op,ini,encl⟩ := read_open_budget pr mf dy M mh rows
  obtain ⟨u,mu,ug⟩ := union_event pr.1 mg
  obtain ⟨w,mw,wh⟩ := union_event pr.1 mh
  refine ⟨u,w,mu,open_line_seq ug op,?_,mw,budgeted_event_union pr mh dy bd hm ini wh,?_⟩
  · intro z mz
    obtain ⟨n,mn,m⟩ := (un _).mp mz
    let i : N V := ⟨n,mn⟩
    exact (ug _).mpr ⟨_,(M+i).num,(encl i).1 z m⟩
  intro z zu no
  obtain ⟨n,mn,hz⟩ := (ug _).mp zu
  let j : N V := ⟨n,mn⟩
  have le : M ≤ j := by
    apply le_of_not_gt
    intro lt
    rcases rows _ mn with ⟨_,eq⟩|⟨i,_,_,_,_,mi,ad,_⟩
    · exact V.laws.empty_spec z ((ordered_inj (M := V) eq).1 ▸ hz)
    let k : N V := ⟨i,mi⟩
    have eq : j = M+k := N.ext ((add_iff (A := M) (B := k)).mp ad)
    exact lt.not_ge (eq.symm ▸ le_add_of_nonneg_right (N.nonneg k))
  obtain ⟨i,eq⟩ := gap le
  have e : (M+i).val = n := congrArg N.val eq
  rw [← e] at hz
  exact (wh _).mpr ⟨_,(M+i).num,(encl i).2 _ hz (fun t => no ((un _).mpr ⟨_,i.num,t⟩))⟩

end
end IU11122
