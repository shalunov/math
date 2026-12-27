import IU11121CutMatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ T₁ A₁ B₁ D₁ J₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ T₂ A₂ B₂ D₂ J₂ C₂ x₂ y₂ v₂ : W'.obj}

theorem algebra_of_random (R : RandomOver V W k) : Algebra V R.bits R.space R.events :=
  ⟨R.product.2.1,R.product.2.2.1⟩

theorem CommonBits.lower (h : CommonBits R s Q U T₁ A₁ B₁ D₁ J₁ C₁)
    (sp : Subproduct R R' p) (ss : V.sub s R'.bits) :
    ∃ T₂ A₂ B₂ D₂ J₂ C₂, SameTables R R' Q U T₁ A₁ B₁ D₁ J₁ C₁ T₂ A₂ B₂ D₂ J₂ C₂ := by
  obtain ⟨_,_,_,t,a,b,d,j,c⟩ := h
  have lower := fun {Y T} (m : OnBits R s Y T) =>
    sp.lower (algebra_of_random R) (algebra_of_random R') ss m
  obtain ⟨_,ht⟩ := lower t
  obtain ⟨_,ha⟩ := lower a
  obtain ⟨_,hb⟩ := lower b
  obtain ⟨_,hd⟩ := lower d
  obtain ⟨_,hj⟩ := lower j
  obtain ⟨_,hc⟩ := lower c
  exact ⟨_,_,_,_,_,_,ht,ha,hb,hd,hj,hc⟩

/-- One restriction of the actual forcing. Every subextension interval
input has a corresponding interval input in the larger extension.
All accepting assignments in the smaller model have the correct root. -/
def CodeProjection {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (s Q U n : V.obj) (i a T A B D J C : W.obj) :=
  ∃ (l : V.obj) (W' : ZFCModel.{0}) (S : RandomOver V W' l) (p : V.obj),
    V.sub s S.bits ∧ Subproduct R S p ∧ CodeSupport S ∧ (Countable V.obj → Countable W'.obj) ∧
    ∃ I b μ T' A' B' D' J' C', Leb W'.toSets I b μ ∧
      SameTables R S Q U T A B D J C T' A' B' D' J' C' ∧
      (∀ x', W'.mem x' I → ∃ x, W.mem x i ∧ Matches R S Q x x') ∧
      ∀ x y x' y' v', W.mem x i → W.mem y i → Matches R S Q x x' → Matches R S Q y y' →
        W'.sub v' W'.omega → Accepts W' (S.old Q) T' A' B' D' J' C' x' y' v' →
          (W'.mem (S.old n) v' ↔ W.atPair a x y)

def Restrictable {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) :=
  ∀ s, V.sub s R.bits → V.AtMost s V.omega →
    ∃ (l : V.obj) (W' : ZFCModel.{0}) (S : RandomOver V W' l) (p : V.obj),
      V.sub s S.bits ∧ Subproduct R S p ∧ CodeSupport S ∧ (Countable V.obj → Countable W'.obj)

theorem project_code (avail : Restrictable R)
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    {i₁ : W.obj} (bi : Interval W.toSets i₁)
    (h : CommonBits R s Q U T₁ A₁ B₁ D₁ J₁ C₁)
    (code : PlaneCode W i₁ a₁ (R.old Q) (R.old U) (R.old n) T₁ A₁ B₁ D₁ J₁ C₁) :
    CodeProjection R s Q U n i₁ a₁ T₁ A₁ B₁ D₁ J₁ C₁ := by
  obtain ⟨l,W',S,p,ss,sp,cs,ct⟩ := avail s h.1 h.2.1
  obtain ⟨_,_,_,_,_,_,same⟩ := h.lower sp ss
  obtain ⟨_,_,_,_,_,_,I,b,μ,_,_,_,lb,_⟩ := binary_lebesgue W'
  refine ⟨l,W',S,p,ss,sp,cs,ct,I,b,μ,_,_,_,_,_,_,lb,same,?_,?_⟩
  · intro x hx
    obtain ⟨o,_,io⟩ := id lb.1.1
    have su := cut_base (R := S) sq ((io _).mp hx).1
    have zero := V.laws.infinity.1.1
    obtain ⟨z,m⟩ := sp.raise cs (V.omega_square sq) ⟨_,(prod_mem sq).mpr ⟨zero,zero⟩⟩ su
    exact ⟨z,m.symm.inside lb.1.1 bi hx,m⟩
  intro x y x' y' v' hx hy mx my sv hv
  exact reflect_value sq cube same mx my sp cs code hx hy sv hv

end
end IU11121.Spectra
