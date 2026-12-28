import IU11121RowsTapeLaw
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

theorem live_end_iff (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {k : Iℕ V} (nd : Node V.toSets κ N r k.val) (mw : V.Map w J V.two) :
    LiveTape V κ N p T w ↔ ∀ i, V.mem i V.omega → ∃ j, V.mem j V.omega ∧
      V.sub i j ∧ TapeEnd V κ N p T j w := by
  constructor
  · intro live i mi
    let a : Iℕ V := ⟨i,mi⟩
    exact ⟨_,(k+a).num,ProductSpace.N.sub.mp (show a ≤ k+a from le_add_of_nonneg_left (ProductSpace.N.nonneg k)),
      live.reaches std tree (α:=k) (β:=k+a) nd (le_add_of_nonneg_right (ProductSpace.N.nonneg _))⟩
  intro freq s i ms ns hit
  obtain ⟨j,mj,sub,h⟩ := freq _ (V.laws.infinity.1.2 _ ns.1)
  exact h.next std sc tree mj mw ms ns hit (sub _ ((V.mem_succ _ _).mpr (.inr rfl)))

theorem tape_law (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (sq : V.Product V.omega V.omega J) (law : Data V J Z b c g μ)
    (pb : 0 < β) (wt : Weight α β x) (mass : Sustains V κ N p T r α.val β.val) :
    ∃ A, V.mem A b ∧ V.sub x (V.app μ A) ∧ ProductClosed V Z c A ∧
      ∀ w, V.mem w A ↔ V.mem w Z ∧ LiveTape V κ N p T w := by
  obtain ⟨j,nr⟩ := labelled tree tree.2.1
  let k : Iℕ V := ⟨j,nr.1⟩
  obtain ⟨f,mf,e⟩ := tape_levels std sc sq law κ p T
  have m : V.Map f V.omega b := ⟨mf.1,fun _ m => ⟨law.field (mf.2 _ m).1,(mf.2 _ m).2⟩⟩
  obtain ⟨A,ma,lo,h⟩ := limsup_lower std law m (weight_cut pb wt) (by
    intro i mi
    let a : Iℕ V := ⟨i,mi⟩
    have le : k ≤ k+a := le_add_of_nonneg_right (ProductSpace.N.nonneg _)
    exact ⟨_,(k+a).num,ProductSpace.N.sub.mp (show a ≤ k+a from le_add_of_nonneg_left (ProductSpace.N.nonneg k)),
      TapeLevel.bound std sc tree (k:=k) nr le sq law (e _ (k+a).num)
        (mf.2 _ (k+a).num).1 pb wt (mass _ (k+a).num)⟩)
  have read (w) : V.mem w A ↔ V.mem w Z ∧ LiveTape V κ N p T w := by
    rw [h]
    apply and_congr_right
    intro mw
    rw [live_end_iff std sc tree (k:=k) nr ((law.alg.1 _).mp mw)]
    exact forall_congr' fun i => forall_congr' fun _ => exists_congr fun l =>
      and_congr_right fun ml => and_congr Iff.rfl ((e _ ml w).trans (and_iff_right mw))
  refine ⟨A,ma,lo,?_,read⟩
  obtain ⟨O,df⟩ := difference V.laws Z A
  refine ⟨O,?_,double_diff (law.sub ma) df⟩
  obtain ⟨R,rr⟩ := V.relate V.omega c (push f (push Z (V.env k.val)))
    (fun z => ∃ U, V.atPair (z 2) (z 0) U ∧
      (∀ w, V.mem w (z 1) ↔ V.sub (z 4) (z 0) ∧ V.mem w (z 3) ∧ ¬ V.mem w U))
    (by sets16410)
  change V.Rel V.omega c R (fun i X => ∃ U, V.atPair f i U ∧
    (∀ w, V.mem w X ↔ V.sub k.val i ∧ V.mem w Z ∧ ¬ V.mem w U)) at rr
  obtain ⟨G,mg,ev⟩ := select rr (by
    intro i mi
    by_cases ki : V.sub k.val i
    · obtain ⟨D,d⟩ := difference V.laws Z (V.app f i)
      exact ⟨D,(law.led.1 _).mpr (local_diff (local_full V J Z)
        ((law.led.1 _).mp (mf.2 _ mi).1) d),_,(mf.2 _ mi).2,fun w =>
          (d _).trans (and_iff_right ki).symm⟩
    exact ⟨V.empty,(law.led.1 _).mpr (local_empty V J Z),_,(mf.2 _ mi).2,fun w =>
      iff_of_false (V.laws.empty_spec _) (fun t => ki t.1)⟩)
  apply opens_unions law.led.1 mg (fun _ t => opens_basic (mg.2 _ t).1)
  intro w
  rw [df]
  constructor
  · rintro ⟨mw,no⟩
    by_contra missing
    apply no
    apply (h _).mpr
    refine ⟨mw,?_⟩
    intro i mi
    let a : Iℕ V := ⟨i,mi⟩
    obtain ⟨U,z,eq⟩ := ev _ (k+a).num
    refine ⟨_,(k+a).num,ProductSpace.N.sub.mp (show a ≤ k+a from le_add_of_nonneg_left (ProductSpace.N.nonneg k)),?_⟩
    rw [map_at mf z]
    exact Classical.byContradiction fun n => missing ⟨_,(k+a).num,(eq _).mpr
      ⟨ProductSpace.N.sub.mp (le_add_of_nonneg_right (ProductSpace.N.nonneg a)),mw,n⟩⟩
  rintro ⟨i,mi,z⟩
  obtain ⟨U,d,eq⟩ := ev _ mi
  obtain ⟨ki,mw,no⟩ := (eq _).mp z
  refine ⟨mw,fun m => no ?_⟩
  rw [← map_at mf d]
  exact (e _ mi w).mpr ⟨mw,((read w).mp m).2.reaches std tree (α:=k) (β:=⟨i,mi⟩) nr ki⟩

end
end IU11121.Spectra.FreshRows
