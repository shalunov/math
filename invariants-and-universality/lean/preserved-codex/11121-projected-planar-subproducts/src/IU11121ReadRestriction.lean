import IU11121PlanarRestriction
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

/-- Here the support also includes both input reals and a truth witness.
For this restriction the entire evaluation exists and is correct in
both directions. The quantifier over restrictions follows the inputs. -/
def PointProjection {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (s Q U n : V.obj) (a T A B D J C x y : W.obj) :=
  ∃ (l : V.obj) (W' : ZFCModel.{0}) (S : RandomOver V W' l) (p : V.obj),
    V.sub s S.bits ∧ Subproduct R S p ∧ CodeSupport S ∧ (Countable V.obj → Countable W'.obj) ∧
    ∃ I b μ T' A' B' D' J' C' x' y', Leb W'.toSets I b μ ∧
      SameTables R S Q U T A B D J C T' A' B' D' J' C' ∧
      W'.mem x' I ∧ W'.mem y' I ∧ Matches R S Q x x' ∧ Matches R S Q y y' ∧
      (∃ v', W'.sub v' W'.omega ∧ Accepts W' (S.old Q) T' A' B' D' J' C' x' y' v') ∧
      (ReadsAt W' (S.old Q) (S.old n) T' A' B' D' J' C' x' y' ↔ W.atPair a x y)

theorem project_point (avail : Restrictable R) (all : CodeSupport R)
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    {i₁ : W.obj} (bi : Interval W.toSets i₁)
    (h : CommonBits R s Q U T₁ A₁ B₁ D₁ J₁ C₁)
    (code : PlaneCode W i₁ a₁ (R.old Q) (R.old U) (R.old n) T₁ A₁ B₁ D₁ J₁ C₁)
    (hx : W.mem x₁ i₁) (hy : W.mem y₁ i₁) :
    PointProjection R s Q U n a₁ T₁ A₁ B₁ D₁ J₁ C₁ x₁ y₁ := by
  obtain ⟨v,sv,ok⟩ := (code.2.2.2.2.2.2.2 _ _ hx hy).1
  have zero := V.laws.infinity.1.1
  have ne : ∃ z, V.mem z Q := ⟨_,(prod_mem sq).mpr ⟨zero,zero⟩⟩
  obtain ⟨_,_,io⟩ := id bi
  obtain ⟨a,sa,ma,ta,bx⟩ := support_step all (V.omega_square sq) ne
    (cut_base (R := R) sq ((io _).mp hx).1) h.1 h.2.1
  obtain ⟨b,sb,mb,tb,by'⟩ := support_step all (V.omega_square sq) ne
    (cut_base (R := R) sq ((io _).mp hy).1) sa ma
  rw [← lift_omega R] at sv
  obtain ⟨c,sc,mc,tc,bv⟩ := support_step all (V.refl_bound _) ⟨_,zero⟩ sv sb mb
  obtain ⟨l,W',S,p,d,sp,cs,ct⟩ := avail c sc mc
  have bs : V.sub b S.bits := fun z m => d z (tc z m)
  have as' : V.sub a S.bits := fun z m => bs z (tb z m)
  have ss : V.sub s S.bits := fun z m => as' z (ta z m)
  obtain ⟨_,_,_,_,_,_,same⟩ := h.lower sp ss
  obtain ⟨_,_,_,_,_,_,I,b',μ,_,_,_,lb,_⟩ := binary_lebesgue W'
  have reduce := fun {t Z z} (sub : V.sub t S.bits) (m : OnBits R t Z z) =>
    sp.lower (algebra_of_random R) (algebra_of_random S) sub m
  obtain ⟨x',mx⟩ := reduce as' bx
  obtain ⟨y',my⟩ := reduce bs by'
  obtain ⟨v',mv⟩ := reduce d bv
  have sub := mv.2.1
  rw [lift_omega S] at sub
  have ok' := (accepted_iff sq cube same mx my mv).mp ok
  have refl' := fun {w} => reflect_value (v₂ := w) sq cube same mx my sp cs code hx hy
  exact ⟨l,W',S,p,ss,sp,cs,ct,I,b',μ,_,_,_,_,_,_,x',y',lb,same,
    mx.inside bi lb.1.1 hx,my.inside bi lb.1.1 hy,mx,my,⟨v',sub,ok'⟩,
    fun ⟨_,s,h,u⟩ => (refl' s h).mp u,
    fun m => ⟨v',sub,ok',(refl' sub ok').mpr m⟩⟩

end
end IU11121.Spectra
