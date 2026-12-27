import IU11121RecursiveSeed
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

theorem same_interval (u : Interval V.toSets i) (v : Interval V.toSets j) : i = j := by
  obtain ⟨a,ua,ea⟩ := u
  obtain ⟨b,ub,eb⟩ := v
  obtain rfl := V.laws.ext a b (fun z => (ua z).trans (ub z).symm)
  exact V.laws.ext i j (fun z => (ea z).trans (eb z).symm)

theorem color (lawV : Law V i b μ p d ρ)
    (cw : V.InfiniteCard w) (nw : V.Next w k)
    (bound : V.AtMost (V.power V.omega) k)
    (mf : V.Map F i X)
    (sup : ∀ x, V.mem x i → V.sub (V.app F x) k ∧ V.AtMost (V.app F x) V.omega)
    (my : V.Map Y k i) (iy : V.InjOn Y k) :
    ∃ D α color s, (∀ a, V.mem a D ↔ V.mem a d ∧ Ample V w k i Y a) ∧
      Selected V i k F Y D α color s ∧ V.InjOn s i := by
  have inf : V.InfiniteCard k := by
    refine ⟨nw.1,.inr ?_⟩
    rcases cw.2 with e|m
    · exact e ▸ nw.2.1
    exact nw.1.1.1 _ nw.2.1 _ m
  have pr := lawV.1.2.1
  have ne : i ≠ V.empty := fun e =>
    (Extension.full_positive pr).2 ((congrArg (V.app μ) e).trans pr.2.2.2.1)
  obtain ⟨D,α,c,s,hD,sel⟩ := schedule_seed cw nw (interval_size lawV.1.1.1 bound)
    (plane_size lawV.1.1 lawV.2.1 inf bound) (inhabited_of_ne ne) mf
    (fun x m => ⟨(sup _ m).1,ZFCModel.trans (sup _ m).2 (small_omega cw)⟩) my
  refine ⟨D,α,c,s,hD,sel,?_⟩
  intro x y hx hy eq
  rw [(sel.2.2.2.2.1 _ hx).2,(sel.2.2.2.2.1 _ hy).2] at eq
  exact sel.2.1 _ _ hx hy (iy _ _ (sel.1.2 _ hx).1 (sel.1.2 _ hy).1 eq)

def OmittedAt {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (i μ a x y α : W.obj) :=
  ∃ (l : V.obj) (W' : ZFCModel.{0}) (S : RandomOver V W' l) (p j Q U n : V.obj),
    Subproduct R S p ∧ CodeSupport S ∧ V.mem j k ∧ ¬ V.mem j l ∧ R.old j = α ∧
    ProdSet V.toSets V.omega V.omega Q ∧ ProdSet V.toSets V.omega Q U ∧ V.mem n V.omega ∧
    ∃ A B C, Program W i (R.old Q) (R.old U) A B C ∧ Decodes W i A B C (R.old n) a ∧
    ∃ I b' μ' p' d' ρ' A' B' C' a' f' g' w' x',
      Identical R S Q U A B C A' B' C' ∧ Program W' I (S.old Q) (S.old U) A' B' C' ∧
      Decodes W' I A' B' C' (S.old n) a' ∧ Weights W' I b' μ' p' d' ρ' a' f' g' w' ∧
      Matches R S Q x x' ∧ W'.mem x' I ∧
      (NullSection W i μ a x ↔ NullSection W' I μ' a' x') ∧
      (∃ v, Truth W A B C x y v ∧ (W.mem (R.old n) v ↔ W.atPair a x y)) ∧
      (∀ z z', W.mem z i → Matches R S Q z z' → (W.atPair a x z ↔ W'.mem z' (W'.app f' x')))

end
end IU11121.Spectra.Recursive
