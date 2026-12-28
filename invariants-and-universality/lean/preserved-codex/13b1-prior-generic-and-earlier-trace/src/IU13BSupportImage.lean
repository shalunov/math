import IU13BSupportInduced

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


theorem recorder (M : Presentation Ω) (c : Fragment.Collapse V H A U f l₀)
    (m : V.mem M.carrier A) :
    ∃ R W, Represents M (V.app f M.carrier) R W ∧
      ∀ {G}, Generic Ω G → Pull V (V.app f M.carrier) R G = Collected V A f G := by
  obtain ⟨R,r⟩ := V.relate (V.app f M.carrier) M.carrier (push A (V.env f))
    (fun s => V.mem (s 1) (s 2) ∧ V.atPair (s 3) (s 1) (s 0)) (by int16410)
  change V.Rel _ _ R (fun x p => V.mem p A ∧ V.atPair f p x) at r
  obtain ⟨W,w⟩ := Sparse.represents M (V.app f M.carrier) R
  refine ⟨R,W,w,?_⟩
  intro G g
  have valid := (to_meets M g).inside
  ext x
  constructor
  · rintro ⟨u,p,hp,t⟩
    obtain ⟨a,b⟩ := (r.2 _ _ u (valid _ hp)).mp t
    exact ⟨p,hp,a,map_at c.maps.1 b⟩
  rintro ⟨p,hp,a,rfl⟩
  have u := (c.reflects a m).mpr (valid _ hp)
  exact ⟨u,p,hp,(r.2 _ _ u (valid _ hp)).mpr ⟨a,(c.maps.1.2 _ a).2⟩⟩

theorem roster_image (c : Fragment.Collapse V H A U f l₀)
    (m : V.Map b V.omega B) (n : V.mem b A) :
    V.Map (V.app f b) V.omega U ∧
      ∀ G, Stream V (V.app f b) (Collected V A f G) = Stream V b G := by
  have y := mapped c.hull m n
  have edge (i) (hi : V.mem i V.omega) :
      V.atPair (V.app f b) i (V.app f (V.app b i)) := by
    have e := (c.graph_entry n (c.hull.digits i hi) (y _ hi)).mpr (m.2 _ hi).2
    rwa [c.digit hi] at e
  have shape (x) (hx : V.mem x (V.app f b)) :
      ∃ i, V.mem i V.omega ∧ x = V.ordered i (V.app f (V.app b i)) := by
    obtain ⟨z,hz,zb,rfl⟩ := (c.graph.image n).mp hx
    obtain ⟨i,hi,rfl⟩ := m.1 _ zb
    exact ⟨i,hi,by rw [c.ordered hz,c.digit hi]⟩
  have val (i) (hi : V.mem i V.omega) : V.app (V.app f b) i = V.app f (V.app b i) := by
    apply V.laws.application _ _ _ (edge i hi)
    intro z e
    obtain ⟨j,_,j'⟩ := shape _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) j'
    rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x h
    obtain ⟨i,hi,e⟩ := shape _ h
    exact ⟨i,hi,e.trans (by rw [val i hi])⟩
  · intro i hi
    rw [val i hi]
    exact ⟨(c.maps.1.2 _ (y i hi)).1,edge i hi⟩
  intro G
  ext i
  apply and_congr_right
  intro hi
  rw [val i hi]
  exact ⟨fun ⟨p,hp,a,k⟩ => c.injective _ _ a (y i hi) k ▸ hp,
    fun hp => ⟨_,hp,y i hi,rfl⟩⟩

end IU13B1.Supports
