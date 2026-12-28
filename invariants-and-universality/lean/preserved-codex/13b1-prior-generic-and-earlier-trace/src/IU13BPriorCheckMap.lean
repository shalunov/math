import IU13BPriorObtain

namespace IU13B1.Prior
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

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


structure CheckMap (M : Presentation Ω) (J X U : V.obj) : Prop where
  graph : V.Map U J X
  label : ∀ x y, V.atPair U x y → Checked V M.carrier x y

theorem check_map (M : Presentation Ω) (J X : V.obj) :
    ∃ Y U, V.sub X Y ∧ CheckMap M J Y U := by
  obtain ⟨W,k',z⟩ := family (x := J) (fun i _ => labels_total V M.carrier i)
  obtain ⟨Y,t,h⟩ := ground_transitive_cover V (V.pair X W)
  have hw := t _ h W ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have hx := t _ h X ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  obtain ⟨R,r⟩ := V.relate J Y (V.env W) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel J Y R (V.atPair W) at r
  obtain ⟨U,m,y⟩ := select r (by
    intro x j
    obtain ⟨n,b⟩ := z x j
    exact ⟨n,(Certificate.entry_inside t hw b).2,b⟩)
  refine ⟨Y,U,t _ hx,m,?_⟩
  intro x v e
  exact ⟨_,k',(map_at m e) ▸ y _ (pair_domain m e).1⟩

def Tells (V : ZFCModel.{0}) (Q L U E τ r p : V.obj) :=
  ∃ q n, V.mem q Q ∧ V.atPair L p q ∧ V.atPair L p r ∧ V.atPair U r n ∧ Belongs V E q n τ

theorem tellsD (V : ZFCModel.{0}) (Q L U E τ r p : Nat) :
    V.D (fun s => Tells V (s Q) (s L) (s U) (s E) (s τ) (s r) (s p)) := by
  unfold Tells
  apply IU16410.ZFCModel.D.some
  apply IU16410.ZFCModel.D.some
  exact (IU16410.ZFCModel.D.atom V 1 (Q+2)).both
    ((IU16410.ZFCModel.D.atPair V (L+2) (p+2) 1).both
    ((IU16410.ZFCModel.D.atPair V (L+2) (p+2) (r+2)).both
    ((IU16410.ZFCModel.D.atPair V (U+2) (r+2) 0).both (dBelongs V (E+2) 1 0 (τ+2)))))

end IU13B1.Prior
