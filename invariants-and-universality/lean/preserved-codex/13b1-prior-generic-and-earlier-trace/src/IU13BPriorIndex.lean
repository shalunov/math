import IU13BPriorRegister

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


theorem index (tree : V.isTrans T) (a : V.mem x T) (I : V.obj)
    (k : V.Product T T K) (d' : V.Product V.omega K D) :
    ∃ r, V.mem r (V.power D) ∧ Indexed V V.omega T I x r := by
  let X := interpret V I x
  by_cases h : Count V X
  · obtain ⟨f,m,j⟩ := h
    obtain ⟨r,u⟩ := V.relate V.omega K (push I (push x (push X (V.env f))))
      (fun s => ∃ z, V.mem z (s 4) ∧ V.atPair (s 5) z (s 0) ∧ Fits V (s 2) (s 3) z (s 1))
      (by apply ZFCModel.D.some; apply ZFCModel.D.both; apply ZFCModel.D.atom
          apply ZFCModel.D.both; apply ZFCModel.D.atPair; exact localD (fitsF 6 7 0 2) V)
    change V.Rel V.omega K r (fun n w => ∃ z, V.mem z X ∧ V.atPair f z n ∧ Fits V I x z w) at u
    refine ⟨r,(V.laws.power_spec _ _).mpr (fun t l => ?_),?_⟩
    · obtain ⟨i,b,p,q,rfl⟩ := u.1 _ l
      exact (product_entry d' _ _).mpr ⟨p,q⟩
    rintro _ rfl _ z a'
    obtain ⟨y,⟨p,l,h'⟩,hz⟩ := (Rise.interpret_iff V I x z).mp a'
    obtain ⟨y₀,p₀⟩ := Certificate.entry_inside tree a h'
    have b := (product_entry k _ _).mpr ⟨y₀,p₀⟩
    obtain ⟨d₀,d₁⟩ := m.2 z a'
    refine ⟨_,y,p,d₀,y₀,p₀,⟨_,rfl,(u.2 _ _ d₀ b).mpr ⟨_,a',d₁,_,_,rfl,l,h',hz.symm⟩⟩,?_⟩
    intro w t
    obtain ⟨i,v,i',v',eq⟩ := u.1 _ t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨z',z₀,j',w'⟩ := (u.2 _ _ d₀ v').mp t
    obtain rfl := j z' z z₀ a' (map_at m j')
    exact w'
  exact ⟨V.empty,(V.laws.power_spec _ _).mpr (fun _ k => (V.laws.empty_spec _ k).elim),
    fun _ y c => (h (show V.AtMost (interpret V I x) V.omega from y ▸ c)).elim⟩

end IU13B1.Prior
