import IU11121RecursiveRows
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
variable {z₁ : W.obj} {z₂ : W'.obj}
variable {b₁ μ₁ p₁ d₁ ρ₁ r₁ T₁ U₁ s₁ f₁ e₁ : W.obj}
         {b₂ μ₂ p₂ d₂ ρ₂ r₂ T₂ s₂ f₂ e₂ : W'.obj}

/-- Row support for one real, independent of every event code. -/
def RealRows {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (x : W.obj) (L : V.obj) :=
  V.sub L k ∧ V.AtMost L V.omega ∧
    ∀ (l : V.obj) (W' : ZFCModel.{0}) (S : RandomOver V W' l) (p Q : V.obj),
      V.sub L l → Subproduct R S p → ProdSet V.toSets V.omega V.omega Q →
        ∃ x', Matches R S Q x x'

theorem real_rows (all : CodeSupport R) (cx : Cut W.toSets x₁) :
    ∃ L, RealRows R x₁ L := by
  obtain ⟨Q,sq⟩ := V.cartesian V.omega V.omega
  have zero := V.laws.infinity.1.1
  obtain ⟨s,sj,sm,on⟩ := all Q (V.omega_square sq)
    ⟨_,(prod_mem (V := V) sq).mpr ⟨zero,zero⟩⟩ _ (cut_base (R := R) sq cx)
  obtain ⟨L,h⟩ := rows R sj sm
  refine ⟨L,h.1,h.2.1,?_⟩
  intro l W' S p Y sub sp sy
  have eq : Y = Q := V.laws.ext _ _ fun z => (sy z).trans (sq z).symm
  subst Y
  exact sp.lower (algebra_of_random R) (algebra_of_random S) (h.into sub S) on

theorem section_null (wt : Weights V i b μ p d ρ a f g w) (hx : V.mem x i) :
    NullSection V i μ a x ↔ V.app g x = V.empty := by
  obtain ⟨sec,ev,_⟩ := wt.2.2.2.2.1 x hx
  rw [ev]
  exact ⟨fun ⟨_,h,z⟩ => section_eq h sec ▸ z,fun h => ⟨_,sec,h⟩⟩

/-- Two separately chosen countable sets of rows suffice simultaneously
for section evaluation at the point. Every outside index stays outside. -/
def JointRead {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (Q U n E X : V.obj) (i μ a A B C x g w : W.obj) :=
  ∃ (l : V.obj) (W' : ZFCModel.{0}) (S : RandomOver V W' l) (p : V.obj),
    UnionOf V.toSets E X l ∧ Subproduct R S p ∧ CodeSupport S ∧
    (Countable V.obj → Countable W'.obj) ∧
    (∀ α, ¬ V.mem α E → ¬ V.mem α X → ¬ V.mem α l) ∧
    ∃ I b' μ' p' d' ρ' A' B' C' a' f' g' w' x',
      Identical R S Q U A B C A' B' C' ∧ Program W' I (S.old Q) (S.old U) A' B' C' ∧
      Decodes W' I A' B' C' (S.old n) a' ∧ Weights W' I b' μ' p' d' ρ' a' f' g' w' ∧
      Matches R S Q x x' ∧ W'.mem x' I ∧ Matches R S Q w w' ∧
      Matches R S Q (W.app g x) (W'.app g' x') ∧
      (NullSection W i μ a x ↔ NullSection W' I μ' a' x') ∧
      ∀ y y', W.mem y i → Matches R S Q y y' →
        ((W.atPair a x y ↔ W'.atPair a' x' y') ∧
         (W.atPair a x y ↔ W'.mem y' (W'.app f' x')))

end
end IU11121.Spectra.Recursive
