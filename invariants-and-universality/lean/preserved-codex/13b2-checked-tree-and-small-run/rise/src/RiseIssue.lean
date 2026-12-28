import RiseSheets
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

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

theorem prepare_CH (sys : System V P L T D₀ φ₀ ψ₀) (θ : Formula) (Γ : V.obj) :
    ∃ k χ H F, Universe V k χ H ∧ V.mem V.omega H ∧ V.mem P H ∧ V.mem V.omegaTwo H ∧ Rule V H F ∧ Validates V θ P L Γ H F := by
  obtain ⟨Y,s⟩ := supplies V P
  let xs := [P,V.omegaTwo,Y]
  obtain ⟨_,_,_,z,k,ω⟩ := universe_above V (dataSet V V.empty xs)
  have e (x) (i : x ∈ xs) := z.transitive _ k _ ((data_iff xs).mpr (.inr (.inr i)))
  have p := e P (by simp [xs])
  have b := proper_rule sys z p (e _ (by simp [xs])) (e _ (by simp [xs])) s
  obtain ⟨F,h,d⟩ := b.both (((tuples z).both (full _ _ z.transitive)).both (bit_rule sys.iter z p θ Γ))
  refine ⟨_,_,_,_,z,ω,p,e _ (by simp [xs]),h,?_⟩
  intro A i c n l
  obtain ⟨j,⟨t,u⟩,r⟩ := d A i l
  exact ⟨j c n,r t (u _ n (refl_bound _ _))⟩


theorem issue_sheet (θ : Formula) (Γ L U α : V.obj)
    (h : Universe V k χ H) (ω : V.mem V.omega H)
    (j : V.mem J H) (u : V.mem P H) (r : Rule V H F)
    (t : V.Product V.omega V.omega T) (v : Cut V P J Q) (p₀ : V.mem p Q) :
    ∃ K, SheetCode V θ P L Γ H F V.omega Q U J T p α K := by
  obtain ⟨S,c,w⟩ := sign_list V Q L U α
  obtain ⟨S',m⟩ := V.cut S (V.env P) (fun s => V.sub (s 0) (s 1)) (by int16410)
  have s : V.sub S' H := fun _ i => h.subset u ((m _).mp i).2
  have a := data_count [p,J] (trans (sub_bound (show V.sub S' S from fun _ i => ((m _).mp i).1)) c)
  have y : V.sub (dataSet V S' [p,J]) H := by
    intro x b
    rcases (data_iff _).mp b with i|rfl|l
    · exact s _ i
    · exact ω
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · exact h.transitive _ u _ ((v _).mp p₀).1
    exact j
  obtain ⟨A,d,a₀,b,g⟩ := closure r y a
  have iω := d _ ((data_iff _).mpr (.inr (.inl rfl)))
  have ip : V.mem p A := d _ ((data_iff _).mpr (.inr (.inr (by simp))))
  obtain ⟨f,l,o⟩ := onto_of_small b ⟨_,iω⟩
  obtain ⟨n,n₀,z⟩ := o _ ip
  obtain ⟨Z,q⟩ := draw θ P L Γ (V.succ J) n l
  obtain ⟨X,x,x'⟩ := sheet true Q L U α l t
  obtain ⟨Y,y',y''⟩ := sheet false Q L U α l t
  refine ⟨_,Z,X,Y,_,A,f,n,_,rfl,rfl,rfl,(V.laws.power_spec _ _).mp x,(V.laws.power_spec _ _).mp y',
    ⟨a₀,b,iω,g,l,?_,n₀,z ▸ (l.2 _ n₀).2,p₀,q⟩,d _ ((data_iff _).mpr (.inr (.inr (by simp)))),?_,x',y''⟩
  · intro _ h
    obtain ⟨_,l₀,rfl⟩ := o _ h
    exact ⟨_,(l.2 _ l₀).2⟩
  intro i t
  obtain ⟨D,d₀,z⟩ := w i t
  have e : V.sub D P := fun _ l => ((v _).mp ((z _).mp l).1).1
  exact ⟨_,d _ ((data_iff _).mpr (.inl ((m _).mpr ⟨d₀,e⟩))),z⟩

end IU13B2.Dyadic.InternalTree.Rise
