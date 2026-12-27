import IU11121RowsBound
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


open IU11122

theorem all_levels {η : V.obj} (pr : Probability V.toSets S c η)
    (meas : Meas V.toSets S c p d h) (sq : ProdSet V.toSets V.omega V.omega Q)
    (cube : ProdSet V.toSets V.omega Q U) (mf : V.Map f V.omega Q)
    (onto : V.Onto f V.omega Q) (ev : Evaluation V i b μ p d ρ A B C r)
    (pg : Program V i Q U A B C) (hm : 0 < M) :
    ∃ e, V.mem e c ∧ Small V η e M.val ∧
      ∀ n, V.mem n V.omega → Restricted V S h f A B C n e V.omega := by
  obtain ⟨u,dy⟩ := make_dyadic V
  obtain ⟨T,rel⟩ := V.relate V.omega c
    (push S (push h (push f (push A (push B (push C (push η (push u (V.env M.val)))))))))
    (fun z => Ticket V (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 0) (z 1))
    (dTicket V 5 6 7 8 9 10 11 12 13 0 1)
  change V.Rel V.omega c T (Ticket V S h f A B C η u M.val) at rel
  obtain ⟨g,mg,read⟩ := select rel (by
    intro n mn
    let j : N V := ⟨n,mn⟩
    by_cases lt : j < M
    · exact ⟨_,sigma_empty pr.1,.inl ⟨N.lt.mp lt,rfl⟩⟩
    obtain ⟨a,eq⟩ := gap (le_of_not_gt lt)
    have sn := V.laws.infinity.1.2 _ mn
    have pos := dy.pos (⟨V.succ n,sn⟩ : N V)
    obtain ⟨e,me,sm,bd⟩ := one_level pr meas sq cube mf onto ev pg a.num pos
    exact ⟨e,me,.inr ⟨a.val,_,a.num,add_iff.mpr (congrArg N.val eq.symm),
      (dy.map.2 _ sn).2,(guarded_small_iff pr me).mpr sm,bd⟩⟩)
  have spec (n) (mn : V.mem n V.omega) :
      (V.mem n M.val ∧ V.app g n = V.empty) ∨
      ∃ a : N V, n = (M+a).val ∧ Small V η (V.app g n) (V.app u (V.succ n)) ∧
        Restricted V S h f A B C a.val (V.app g n) V.omega := by
    rcases read n mn with t|⟨a,k,ma,ad,ue,guard,bound⟩
    · exact .inl t
    refine .inr ⟨⟨a,ma⟩,(add_iff (A := M) (B := ⟨a,ma⟩)).mp ad,?_,bound⟩
    rw [map_at dy.map ue]
    exact (guarded_small_iff pr (mg.2 _ mn).1).mp guard
  have bd : Budgeted V η u g := by
    intro n mn
    rcases spec n mn with ⟨_,eq⟩|⟨_,_,sm,_⟩
    · rw [eq]; exact empty_line_small pr _
    exact sm
  have ini (n) (lt : V.mem n M.val) : V.app g n = V.empty := by
    rcases spec _ (V.omega_ord.1 _ M.num _ lt) with ⟨_,eq⟩|⟨a,rfl,_⟩
    · exact eq
    exact ((le_add_of_nonneg_right (a := M) (N.nonneg a)).not_gt (N.lt.mpr lt)).elim
  obtain ⟨e,me,un⟩ := union_event pr.1 mg
  refine ⟨e,me,budgeted_event_union pr mg dy bd hm ini un,?_⟩
  intro n mn
  let j : N V := ⟨n,mn⟩
  have le : M ≤ M+j := le_add_of_nonneg_right (N.nonneg _)
  rcases spec _ (M+j).num with ⟨lt,_⟩|⟨a,eq,_,l,ml,rule⟩
  · exact (le.not_gt (N.lt.mpr lt)).elim
  obtain rfl : j = a := add_left_cancel (N.ext eq)
  exact ⟨l,ml,fun z x y v mz no => rule z x y v mz
    (fun m => no ((un _).mpr ⟨_,(M+j).num,m⟩))⟩

theorem bounded_image {η : V.obj} (pr : Probability V.toSets S c η)
    (meas : Meas V.toSets S c p d h) (sq : ProdSet V.toSets V.omega V.omega Q)
    (cube : ProdSet V.toSets V.omega Q U) (mf : V.Map f V.omega Q)
    (onto : V.Onto f V.omega Q) (ev : Evaluation V i b μ p d ρ A B C r)
    (pg : Program V i Q U A B C) (hm : 0 < M) (a : V.obj) :
    ∃ e G, V.mem e c ∧ Small V η e M.val ∧ V.sub G p ∧ Bounded V G f A B C ∧
      ∀ w, V.mem w G ↔ ∃ z, V.mem z S ∧ ¬ V.mem z e ∧ V.mem z a ∧ V.app h z = w := by
  obtain ⟨e,me,sm,rows⟩ := all_levels pr meas sq cube mf onto ev pg hm
  obtain ⟨G,hG⟩ := V.cut p (push S (push e (push a (V.env h))))
    (fun t => ∃ z, V.mem z (t 1) ∧ ¬ V.mem z (t 2) ∧ V.mem z (t 3) ∧ V.atPair (t 4) z (t 0))
    (by sets16410)
  have read (w) : V.mem w G ↔ ∃ z, V.mem z S ∧ ¬ V.mem z e ∧ V.mem z a ∧ V.app h z = w := by
    rw [hG]
    constructor
    · rintro ⟨_,z,mz,ne,za,hw⟩
      exact ⟨z,mz,ne,za,map_at meas.1 hw⟩
    rintro ⟨z,mz,ne,za,rfl⟩
    exact ⟨(meas.1.2 _ mz).1,z,mz,ne,za,(meas.1.2 _ mz).2⟩
  refine ⟨e,G,me,sm,fun _ m => ((hG _).mp m).1,?_,read⟩
  intro n mn
  obtain ⟨l,ml,rule⟩ := rows _ mn
  refine ⟨l,ml,?_⟩
  intro x y v xy
  obtain ⟨z,mz,ne,_,hw⟩ := (hG _).mp xy |>.2
  exact rule z x y v mz ne hw

end
end IU11121.Spectra.FreshRows
