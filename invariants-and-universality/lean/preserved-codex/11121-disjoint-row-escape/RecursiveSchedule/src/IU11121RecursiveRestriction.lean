import IU11121RecursiveTransfer
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ i₁ t₁ A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ i₂ t₂ A₂ B₂ C₂ x₂ y₂ v₂ : W'.obj}

theorem raise_nat (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sv : W'.sub v₂ W'.omega) : ∃ v, Matches R R' V.omega v v₂ :=
  sp.raise cs (V.refl_bound _) ⟨_,V.laws.infinity.1.1⟩ (by rw [lift_omega]; exact sv)

theorem transfer_rank (sq : ProdSet V.toSets V.omega V.omega Q)
    (sp : Subproduct R R' p) (cs : CodeSupport R')
    (mc : Matches R R' Q C₁ C₂) (rank : Ranked W C₁) : Ranked W' C₂ := by
  rintro H sub ⟨n,hn⟩
  obtain ⟨T,mt⟩ := raise_nat sp cs sub
  obtain ⟨_,_,m⟩ := mt.symm.move hn
  obtain ⟨z,hz,minimal⟩ := rank T (by rw [← lift_omega R]; exact mt.1) ⟨_,m⟩
  obtain ⟨a,rfl,h⟩ := mt.move hz
  refine ⟨_,h,?_⟩
  intro b e hb
  obtain ⟨_,ee,bb⟩ := Matches.ex_child sq mc.symm mt.symm a ⟨b,e,hb⟩
  exact minimal _ ee bb

theorem transfer_program (sq : ProdSet V.toSets V.omega V.omega Q)
    (cube : ProdSet V.toSets V.omega Q U)
    (sp : Subproduct R R' p) (cs : CodeSupport R')
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (int : Interval W.toSets i₁) (int' : Interval W'.toSets i₂)
    (prog : Program W i₁ (R.old Q) (R.old U) A₁ B₁ C₁) :
    Program W' i₂ (R'.old Q) (R'.old U) A₂ B₂ C₂ :=
  ⟨eq.1.2.1,eq.2.1.2.1,eq.2.2.2.1,transfer_rays cube eq.1 int int' prog.2.2.2.1,
    transfer_rays cube eq.2.1 int int' prog.2.2.2.2.1,transfer_rank sq sp cs eq.2.2 prog.2.2.2.2.2⟩

theorem reflect_event (sq : ProdSet V.toSets V.omega V.omega Q)
    (cube : ProdSet V.toSets V.omega Q U)
    (sp : Subproduct R R' p) (cs : CodeSupport R')
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (rank : Ranked W C₁)
    (read : Decodes W i₁ A₁ B₁ C₁ (R.old n) a₁)
    (read' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂)
    (hx : W.mem x₁ i₁) (hy : W.mem y₁ i₁) (hx' : W'.mem x₂ i₂) (hy' : W'.mem y₂ i₂)
    (mx : Matches R R' Q x₁ x₂) (my : Matches R R' Q y₁ y₂) :
    W.atPair a₁ x₁ y₁ ↔ W'.atPair a₂ x₂ y₂ := by
  obtain ⟨v,hv,tv⟩ := read _ _ hx hy
  obtain ⟨u,hu,tu⟩ := read' _ _ hx' hy'
  obtain ⟨w,mw⟩ := raise_nat sp cs hu.1
  have hw := transfer_truth sq cube ⟨eq.1.symm,eq.2.1.symm,eq.2.2.symm⟩
    mx.symm my.symm mw.symm hu
  obtain rfl := rank.unique hv hw
  exact tv.symm.trans ((mw.2.2 n).trans tu)

theorem raise_point (sq : ProdSet V.toSets V.omega V.omega Q)
    (sp : Subproduct R R' p) (cs : CodeSupport R')
    (int : Interval W.toSets i₁) (int' : Interval W'.toSets i₂)
    (hx' : W'.mem x₂ i₂) : ∃ x, W.mem x i₁ ∧ Matches R R' Q x x₂ := by
  obtain ⟨_,_,io⟩ := id int'
  have zero := V.laws.infinity.1.1
  obtain ⟨z,m⟩ := sp.raise cs (V.omega_square sq) ⟨_,(prod_mem sq).mpr ⟨zero,zero⟩⟩
    (cut_base (R := R') sq ((io _).mp hx').1)
  exact ⟨z,m.symm.inside int' int hx',m⟩

end
end IU11121.Spectra.Recursive
