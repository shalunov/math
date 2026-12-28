import IU11121RowsClopenLusin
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

theorem ClopenOn.window (cl : ClopenOn V J H A) (sp : Space V J Z) (sz : V.sub H Z) :
    ∃ K, FiniteSubset V.toSets K J ∧ ∀ r t, V.mem r H → V.mem t H →
      SameBits V K r t → (V.mem r A ↔ V.mem t A) := by
  obtain ⟨K,fin,ctrl⟩ := cl
  refine ⟨K,fin,?_⟩
  intro r t mr mt eq
  have a := (sp _).mp (sz _ mr)
  have b := (sp _).mp (sz _ mt)
  apply ctrl r t mr mt
  intro z l hz
  exact ⟨fun h => ((eq _ hz).symm.trans (map_at a h)) ▸ (b.2 _ (fin.1 _ hz)).2,
    fun h => ((eq _ hz).trans (map_at b h)) ▸ (a.2 _ (fin.1 _ hz)).2⟩

def SingleAnswer (V : ZFCModel.{0}) (H I f K w : V.obj) :=
  ∃ i, V.mem i I ∧ ∀ t, V.mem t H → SameBits V K w t → V.mem t (V.app f i)

theorem uniform_window (std : StandardApp V) (law : Data V J Z b c g μ)
    (cnt : V.AtMost J V.omega) (ch : ProductClosed V Z c H) (ca : ClopenOn V J H A)
    (cf : ∀ i, V.mem i I → ClopenOn V J H (V.app f i))
    (cover : ∀ x, V.mem x H → V.mem x A → ∃ i, V.mem i I ∧ V.mem x (V.app f i)) :
    ∃ K, FiniteSubset V.toSets K J ∧
      ∀ x, V.mem x H → V.mem x A → SingleAnswer V H I f K x := by
  have hz : V.sub H Z := fun w mw => ((ch.adhesion law w).mp mw).1
  obtain ⟨F,win⟩ := finite_windows cnt
  obtain ⟨R,rr⟩ := V.relate V.omega Z (push H (push A (push I (push f (V.env F)))))
    (fun z => V.mem (z 1) (z 2) ∧ V.mem (z 1) (z 3) ∧
      ¬SingleAnswer V (z 2) (z 4) (z 5) (V.app (z 6) (z 0)) (z 1))
    (by unfold SingleAnswer SameBits;solveTree11121 std)
  change V.Rel V.omega Z R (fun n w => V.mem w H ∧ V.mem w A ∧
    ¬SingleAnswer V H I f (V.app F n) w) at rr
  by_contra bad
  obtain ⟨G,pf,cof⟩ := cofinal_ultra rr (by
    intro n mn
    by_contra no
    exact bad ⟨_,win.2.1 _ mn,fun w mw ma =>
      Classical.byContradiction fun miss => no ⟨w,hz _ mw,mw,ma,miss⟩⟩)
  obtain ⟨w,mw,sel⟩ := point law.alg.1 pf
  have wh : V.mem w H := by
    refine (ch.adhesion law w).mpr ⟨mw,?_⟩
    intro K fin
    obtain ⟨D,md,agree⟩ := finite_test law.alg.1 pf.1 mw sel fin
    obtain ⟨_,t,_,_,_,⟨mt,_⟩,td⟩ := cof _ md _ V.laws.infinity.1.1
    exact ⟨t,mt,agree _ td⟩
  obtain ⟨K,fk,ake⟩ := ca.window law.alg.1 hz
  obtain ⟨D,md,agree⟩ := finite_test law.alg.1 pf.1 mw sel fk
  obtain ⟨_,v,_,_,_,⟨vh,va,_⟩,vd⟩ := cof _ md _ V.laws.infinity.1.1
  obtain ⟨i,mi,wi⟩ := cover _ wh ((ake v w vh wh (agree _ vd)).mp va)
  obtain ⟨L,fl,ile⟩ := (cf i mi).window law.alg.1 hz
  obtain ⟨E,me,eq⟩ := finite_test law.alg.1 pf.1 mw sel fl
  obtain ⟨n,mn,high⟩ := win.2.2 _ fl
  obtain ⟨j,x,mj,nj,_,⟨_,_,no⟩,xe⟩ := cof _ me _ mn
  refine no ⟨i,mi,?_⟩
  intro t mt xt
  exact (ile w t wh mt (fun a ha => (eq _ xe a ha).symm.trans
    (xt _ (high j mj nj _ ha)))).mp wi

end
end IU11121.Spectra.FreshRows
