import IU11121RowsExhaust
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


theorem charge_join_le (al : FieldE V i b) (hf : ChargeE V b f)
    (ma : V.mem a b) (md : V.mem d b) :
    qty V f (joinE V a d) ≤ qty V f a + qty V f d := by
  have m := inO al md ma
  have eq := hf.2 a _ (joinE V a d) ma m
    (fun z l r => ((onO _ _ _ _).mp r).2 l) (by intro z;rw [onJ,onO];tauto)
  rw [← eq]
  exact add_le_add_right (charge_le al hf md m fun _ h => ((onO _ _ _ _).mp h).1) _

theorem grow_control (sig : Sigma V.toSets p e) (cf : ChargeE V e f) (cg : ChargeE V e g)
    (ma : V.mem a e) (md : V.mem d e) :
    qty V f (joinE V a d) ≤ qty V f a + qty V f d ∧
    qty V g (omitE V p (joinE V a d)) ≤ qty V g (omitE V p d) := by
  have al := sigma_field sig
  refine ⟨charge_join_le al cf ma md,charge_le al cg
    (inO al al.2.1 md) (inO al al.2.1 (inJ al ma md)) ?_⟩
  intro z m
  rw [onO,onJ] at m
  exact (onO _ _ _ _).mpr ⟨m.1,fun h => m.2 (.inr h)⟩

def SmallBoth (V : ZFCModel.{0}) (p e f g : V.obj) :=
  ∀ z : Amount V, 0 < z → ∃ u, V.mem u e ∧ qty V f u < z ∧ qty V g (omitE V p u) < z

theorem half_separate (pr : Probability V.toSets p e μ) (cf : ChargeE V e f) (cg : ChargeE V e g)
    (df : TwiceBound V e f μ) (small : SmallBoth V p e f g) (z : Amount V) (pos : 0 < z) :
    ∃ u, V.mem u e ∧ qty V f u ≤ z ∧ qty V g (omitE V p u) = 0 := by
  have al := sigma_field pr.1
  obtain ⟨S,cs⟩ := V.cut e (push f (V.env z.val))
    (fun s => ∃ t, V.atPair (s 1) (s 0) t ∧ V.sub t (s 2) ∧ ¬ t = s 2) (by int16410)
  have read (a) : V.mem a S ↔ V.mem a e ∧ qty V f a < z := by
    refine (cs a).trans (and_congr_right fun ma => ?_)
    constructor
    · rintro ⟨t,p,sub,ne⟩
      change V.atPair f a t at p
      have eq := (qty_val cf.1 ma).trans (map_at cf.1 p)
      exact lt_of_le_of_ne (show V.sub (qty V f a).val z.val by rw [eq];exact sub)
        fun h => ne (eq.symm.trans (congrArg Amount.val h))
    intro lt
    exact ⟨_,qty_at cf.1 ma,lt.le,fun h => lt.ne (amount_eq h)⟩
  have init := (read _).mpr ⟨inE al,by rw [charge_zero al cf];exact pos⟩
  obtain ⟨F,a,mF,inc,un,all,zero⟩ := exhaust_sequence pr.1 cg
    (fun _ m => ((read _).mp m).1) init (by
      intro u q mu pq
      obtain ⟨me,lt⟩ := (read _).mp mu
      obtain ⟨δ,pδ,gap⟩ := amount_approx lt
      obtain ⟨r,pr',no⟩ := ratio_below pq
      obtain ⟨d,md,lf,lg⟩ := small (min δ r) (lt_min pδ pr')
      obtain ⟨l,k⟩ := grow_control pr.1 cf cg me md
      refine ⟨_,(read _).mpr ⟨inJ al me md,?_⟩,fun x m => (onJ _ _ _ _).mpr (.inl m),?_⟩
      · exact (l.trans_lt (add_lt_add_right (lf.trans_le (min_le_left _ _)) _)).trans_le gap
      exact fun m => no ((k.trans (lg.le.trans (min_le_right _ _))) _ m))
  exact ⟨a,pr.1.2.2.2 _ _ mF un,bounded_limit pr cf df mF inc un
    (fun _ m => ((read _).mp (all _ m)).2.le),zero⟩

end
end IU11121.Spectra.FreshRows
