import RiseStops
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

theorem close_root (δ₀ : V.mem δ V.omegaTwo) (c : V.Cofinality V.omegaOne δ) (m : Count V A) :
    ∃ β, V.mem β δ ∧ ∀ x, V.mem x A → V.mem x δ → V.mem x β := by
  have o := ord_mem V.laws.omegaTwo_spec.1.1 δ₀
  obtain ⟨S,h⟩ := V.cut A (V.env δ) (fun s => V.mem (s 0) (s 1)) (by int16410)
  have s : V.sub S δ := fun _ t => ((h _).mp t).2
  obtain ⟨g,w,_⟩ := c.2.1
  have n := (w.2 _ V.laws.omegaOne_spec.2.1).1
  by_cases j : ∃ x, V.mem x S
  · have t := trans (sub_bound (show V.sub S A from fun _ k => ((h _).mp k).1)) m
    obtain ⟨f,u,v⟩ := onto_of_small t j
    apply Classical.byContradiction
    intro no
    apply c.2.2 _ V.laws.omegaOne_spec.2.1
    refine ⟨f,⟨u.1,fun _ i => ⟨s _ (u.2 _ i).1,(u.2 _ i).2⟩⟩,?_⟩
    intro x i
    apply Classical.byContradiction
    intro bad
    refine no ⟨x,i,?_⟩
    intro y a b
    obtain ⟨k,l,z⟩ := v _ ((h _).mpr ⟨a,b⟩)
    rcases o.2.2 _ _ b i with e|e|e
    · exact (bad ⟨_,l,.inl (e.symm.trans z.symm)⟩).elim
    · exact e
    exact (bad ⟨_,l,.inr (z.symm ▸ e)⟩).elim
  exact ⟨_,n,fun _ a b => (j ⟨_,(h _).mpr ⟨a,b⟩⟩).elim⟩

theorem first_copy (c : Count V A) (t : Stamp V θ₀ P L Γ H F V.omega U β Z p A f n) :
    ∃ a, V.mem a V.omegaTwo ∧ Earliest V θ₀ P L Γ H F V.omega U V.omegaTwo β Z a := by
  obtain ⟨S,j⟩ := V.cut A (V.env V.omegaTwo) (fun s => V.mem (s 0) (s 1)) (by int16410)
  have k : V.sub S A := fun _ i => ((j _).mp i).1
  obtain ⟨a,i,w⟩ := strict_bound (show V.sub S V.omegaTwo from fun _ i => ((j _).mp i).2)
    (trans (trans (sub_bound k) c) (count_bound V))
  obtain ⟨D,d⟩ := V.cut V.omegaTwo (push β (push Z (push P (push L (push Γ (push H (push F (push V.omega (push U (V.env V.omegaTwo))))))))))
    (fun s => Appears V θ₀ (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 1) (s 2) (s 0))
    (by unfold Appears
        repeat first | apply dStamp | apply ZFCModel.D.both | apply ZFCModel.D.every
                     | apply ZFCModel.D.atom | apply ZFCModel.D.imp | apply ZFCModel.D.some)
  change ∀ x, V.mem x D ↔ V.mem x V.omegaTwo ∧ Appears V θ₀ P L Γ H F V.omega U V.omegaTwo β Z x at d
  have b := (d _).mpr ⟨i,_,_,_,_,t,fun _ u v => w _ ((j _).mpr ⟨u,v⟩)⟩
  obtain ⟨x,y,z⟩ := V.laws.foundation D (nonempty_set b)
  obtain ⟨v,l⟩ := (d _).mp y
  exact ⟨_,v,l,fun _ m a => z _ m ((d _).mpr ⟨V.laws.omegaTwo_spec.1.1.1 _ v _ m,a⟩)⟩

end IU13B2.Dyadic.InternalTree.Rise
