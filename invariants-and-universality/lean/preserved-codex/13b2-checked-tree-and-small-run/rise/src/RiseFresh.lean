import RiseCollapseOne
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

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

theorem fresh_after (m : V.Map f V.omegaOne (C V)) (i : V.InjOn f V.omegaOne)
    (w : Valid V p) (h : V.mem a V.omegaOne) :
    ∃ x, V.mem x V.omegaOne ∧ V.mem a x ∧ ¬ Has V p (V.app f x) := by
  obtain ⟨A,s,b⟩ := w.2.2.1
  obtain ⟨B,t⟩ := V.cut V.omegaOne (push A (V.env f))
    (fun r => ∃ y, V.mem y (r 1) ∧ V.atPair (r 2) (r 0) y) (by int16410)
  have sub : V.sub B V.omegaOne := fun _ z => ((t _).mp z).1
  have sm : Count V B := by
    obtain ⟨u,r⟩ := V.relate B A (V.env f) (fun e => V.atPair (e 2) (e 0) (e 1)) (by int16410)
    apply trans (disjoint_codes r _ _) s
    · exact fun _ e => ((t _).mp e).2
    intro x y _ j k _ q l
    exact i _ _ (sub _ j) (sub _ k) ((map_at m q).trans (map_at m l).symm)
  have sb : Count V (V.succ a) := add_countable (x := a) (below_one h)
    (fun _ b => (V.mem_succ _ _).mp b)
  obtain ⟨U,c,d⟩ := count_union sb sm
  by_contra n
  apply smaller V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1
  apply trans (sub_bound _) c
  intro x k
  apply (d _).mpr
  rcases V.laws.omegaOne_spec.1.1.2.2 _ _ k h with rfl|v|v
  · exact .inl (end_mem _ _)
  · exact .inl ((V.mem_succ _ _).mpr (.inl v))
  have l : Has V p (V.app f x) := Classical.byContradiction fun z => n ⟨_,k,v,z⟩
  exact .inr ((t _).mpr ⟨k,_,(b _).mpr l,(m.2 _ k).2⟩)

theorem generic_match (g : Generic (first V) G)
    (m : V.Map f V.omegaOne (C V)) (i : V.InjOn f V.omegaOne)
    (l : V.Map u V.omegaOne (C V)) (h : V.mem a V.omegaOne) :
    ∃ n, V.mem n V.omegaOne ∧ V.mem a n ∧
      (Ext g).app (Dyadic.F g) (ck g (V.app f n)) = ck g (V.app u n) := by
  obtain ⟨D,d⟩ := V.cut (pres V).carrier (push f (push u (V.env a)))
    (fun s => ∃ n x y, V.mem (s 3) n ∧ V.atPair (s 1) n x ∧ V.atPair (s 2) n y ∧
      V.atPair (s 0) x y) (by int16410)
  obtain ⟨p,b,t⟩ := meet_set g (d := D) (fun p k => by
    obtain ⟨n,j,e,z⟩ := fresh_after m i k h
    obtain ⟨q,s,v⟩ := single k (m.2 _ j).1 (l.2 _ j).1 z
    exact ⟨q,s,(d _).mpr ⟨((pres V).valid _).mpr s.1,_,_,_,e,(m.2 _ j).2,(l.2 _ j).2,v⟩⟩)
  obtain ⟨_,n,_,_,e,z,r,w⟩ := (d _).mp t
  refine ⟨n,(pair_domain m z).1,e,?_⟩
  rw [map_at m z,map_at l r]
  exact f_at g b w

end IU13B2.Dyadic.InternalTree.Rise
