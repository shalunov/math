import IU11121RowsCoverCost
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

variable {A' B' μ' S' E' : W.obj}

def Separated {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (A : V.obj) (A' : W.obj) :=
  ∀ i j, V.mem i V.omega → V.mem j V.omega →
    V.sub (V.app A i) (V.app A j) ∨ V.sub (V.app A j) (V.app A i) ∨
    (Disjoint V.toSets (V.app A i) (V.app A j) ∧
      Disjoint W.toSets (W.app A' (R.old i)) (W.app A' (R.old j)))

theorem split_cost (pr : Probability V.toSets S b μ) (pr' : Probability W.toSets S' B' μ')
    (mA : V.Map A V.omega b) (mA' : W.Map A' W.omega B') 
    (law : ∀ j, V.mem j V.omega → R.old (V.app μ (V.app A j)) = W.app μ' (W.app A' (R.old j)))
    (nested' : Separated R A A')
    (st : V.sub t V.omega) (mj : V.mem j V.omega) (ih : Fits R A μ t A' B' μ') :
    Fits R A μ (V.adjoin t j) A' B' μ' := by
  intro u sub a cup e me cov
  have ju (i) (mi : V.mem i u) := (V.adjoin_iff _ _ _).mp (sub i mi)
  have su : V.sub u V.omega := fun i mi => (ju i mi).elim (st i) (fun eq => eq.symm ▸ mj)
  have all := (cup_iff mA su).mp cup
  by_cases hit : V.mem j u
  case neg => exact ih u (fun i m => (ju _ m).resolve_right (fun eq => hit (eq ▸ m))) a cup e me cov
  by_cases big : ∃ i, V.mem i u ∧ i ≠ j ∧ V.sub (V.app A j) (V.app A i)
  · obtain ⟨i,mi,ne,dom⟩ := big
    obtain ⟨w,hw⟩ := V.cut u (V.env j) (fun z => ¬z 0 = z 1) (by sets16410)
    have sw : V.sub w t := fun z h => (ju z ((hw _).mp h).1).resolve_right ((hw _).mp h).2
    refine ih w sw a ?_ e me (fun l m => cov l ((hw _).mp m).1)
    apply (cup_iff mA (fun l m => st _ (sw l m))).mpr
    intro z
    rw [all]
    constructor
    · rintro ⟨l,ml,h⟩
      by_cases eq : l = j
      · subst l
        exact ⟨i,(hw _).mpr ⟨mi,ne⟩,dom z h⟩
      exact ⟨l,(hw _).mpr ⟨ml,eq⟩,h⟩
    exact fun ⟨l,ml,h⟩ => ⟨l,((hw _).mp ml).1,h⟩
  obtain ⟨w,hw⟩ := V.cut u (push A (V.env (V.app A j)))
    (fun z => ∃ v, V.atPair (z 1) (z 0) v ∧ ¬ V.sub v (z 2)) (by sets16410)
  have read (i) : V.mem i w ↔ V.mem i u ∧ ¬ V.sub (V.app A i) (V.app A j) := by
    rw [hw]
    exact and_congr_right fun mi => ⟨fun ⟨_,ev,h⟩ => (map_at mA ev).symm ▸ h,
      fun h => ⟨_,(mA.2 _ (su _ mi)).2,h⟩⟩
  have sw (i) (m : V.mem i w) : V.mem i t := by
    obtain ⟨mi,nd⟩ := (read _).mp m
    exact (ju _ mi).resolve_right (fun eq => nd (by rw [eq];exact fun _ h => h))
  have sep (i) (m : V.mem i w) :
      Disjoint V.toSets (V.app A j) (V.app A i) ∧
      Disjoint W.toSets (W.app A' (R.old j)) (W.app A' (R.old i)) := by
    obtain ⟨mi,nd⟩ := (read _).mp m
    exact ((nested' j i mj (su _ mi)).resolve_left (fun h => big
      ⟨i,mi,fun eq => nd (by rw [eq];exact fun _ h => h),h⟩)).resolve_left nd
  have ws : V.sub w V.omega := fun i m => st _ (sw i m)
  obtain ⟨r,mr,cr⟩ := slice_cup pr.1 (sub_bound ws) mA ws
  have rr := (cup_iff mA ws).mp cr
  have dis : Disjoint V.toSets (V.app A j) r := by
    intro z h m
    obtain ⟨i,mi,k⟩ := (rr _).mp m
    exact (sep _ mi).1 _ h k
  have un : UnionOf V.toSets (V.app A j) r a := by
    intro z
    rw [all,rr]
    constructor
    · rintro ⟨i,mi,h⟩
      by_cases d : V.sub (V.app A i) (V.app A j)
      · exact .inl (d _ h)
      exact .inr ⟨i,(read _).mpr ⟨mi,d⟩,h⟩
    rintro (h|⟨i,mi,h⟩)
    · exact ⟨j,hit,h⟩
    exact ⟨i,((read _).mp mi).1,h⟩
  have mh := (mA.2 _ mj).1
  have mh' := (mA'.2 _ ((old_nat R _).mpr mj)).1
  obtain ⟨c,dc⟩ := difference W.laws e (W.app A' (R.old j))
  obtain ⟨mc,plus⟩ := difference_law pr' me mh' (cov j hit) dc
  have cmp := ih w sw r cr c mc (by
    intro i mi z mz
    exact (dc z).mpr ⟨cov i ((read _).mp mi).1 z mz,fun h => (sep i mi).2 z h mz⟩)
  obtain ⟨a',ma',ca'⟩ := slice_cup pr.1 (sub_bound su) mA su
  obtain rfl := cup_unique cup ca'
  have cut := pr.2.2.1
  have cut' := pr'.2.2.1
  exact add_mono (carry_cut R (cut _ mh)) (carry_cut R (cut _ mr)) (carry_cut R (cut _ ma'))
    (cut' _ mh') (cut' _ mc) (cut' _ me)
    (carry_sum R (cut _ mh) (cut _ mr) (cut _ ma') (pr.2.2.2.2.2.1 _ _ _ mh mr dis un))
    plus (by rw [law j mj];exact fun _ h => h) cmp

end
end IU11121.Spectra.FreshRows
