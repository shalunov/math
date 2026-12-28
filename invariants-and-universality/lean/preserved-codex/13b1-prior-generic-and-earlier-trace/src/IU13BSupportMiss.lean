import IU13BSupportBound

namespace IU13B1.Supports
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}


/-- Foundation in the extension, with its actual generic as a parameter. -/
theorem first_missed {K' : ZFCModel.{0}} {e : Inclusion V K'} {I' : K'.obj}
    {F' : V.obj → V.obj → Prop} (vis : Visible e I' G)
    (rel : V.Rel X P R F') (o : V.isTrans X)
    (miss : ∃ i, V.mem i X ∧ ∃ y, V.mem y P ∧ F' i y ∧ y ∉ G) :
    ∃ i, V.mem i X ∧ (∃ y, V.mem y P ∧ F' i y ∧ y ∉ G) ∧
      ∀ j, V.mem j i → ∀ y, V.mem y P → F' j y → y ∈ G := by
  obtain ⟨B',b'⟩ := K'.cut (e.j X) (push (e.j P) (push (e.j R) (K'.env I')))
    (fun s => ∃ y, K'.mem y (s 1) ∧ K'.atPair (s 2) (s 0) y ∧ ¬ K'.mem y (s 3))
    (by int16410)
  change ∀ i, K'.mem i B' ↔ K'.mem i (e.j X) ∧
    ∃ y, K'.mem y (e.j P) ∧ K'.atPair (e.j R) i y ∧ ¬ K'.mem y I' at b'
  have read (i : V.obj) : K'.mem (e.j i) B' ↔
      V.mem i X ∧ ∃ y, V.mem y P ∧ F' i y ∧ y ∉ G := by
    rw [b',e.mem]
    constructor
    · rintro ⟨hi,y,m,l,n⟩
      obtain ⟨z,hz,rfl⟩ := (e.members _ _).mp m
      exact ⟨hi,z,hz,(rel.2 _ _ hi hz).mp ((e.graph _ _ _).mp l),
        fun h => n ((vis _).mpr ⟨_,h,rfl⟩)⟩
    rintro ⟨hi,y,m,l,n⟩
    refine ⟨hi,_,(e.mem _ _).mpr m,(e.graph _ _ _).mpr ((rel.2 _ _ hi m).mpr l),?_⟩
    intro w
    obtain ⟨z,hz,z'⟩ := (vis _).mp w
    exact n ((e.inj _ _ z') ▸ hz)
  obtain ⟨x,hx⟩ := miss
  obtain ⟨u,m,least⟩ := K'.laws.foundation _ (nonempty_set ((read x).mpr hx))
  obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp (((b' _).mp m).1)
  exact ⟨i,hi,((read _).mp m).2,fun j ji y hy f =>
    Classical.byContradiction fun n => least _ ((e.mem _ _).mpr ji)
      ((read _).mpr ⟨o _ hi _ ji,y,hy,f,n⟩)⟩

end IU13B1.Supports
