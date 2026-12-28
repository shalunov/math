import RiseReflecting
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

theorem collapse_count (g : Generic (first V) G)
    (m : Count (Ext g) (ck g X)) : Count V X := by
  let M := pres V
  let e := checkInclusion M g
  obtain ⟨f,l,z⟩ := m
  obtain ⟨τ,rfl⟩ := as_name g f
  obtain ⟨Y,y⟩ := V.cartesian X V.omega
  obtain ⟨U,t⟩ := Cross.digits M Y τ
  obtain ⟨R,s⟩ := V.relate V.omega M.carrier (push X (V.env U))
    (fun e => ∃ x t, V.mem x (e 2) ∧ t = V.ordered x (e 0) ∧ V.atPair (e 3) t (e 1)) (by int16410)
  change V.Rel V.omega M.carrier R (fun i p => ∃ x u, V.mem x X ∧ u = V.ordered x i ∧ V.atPair U u p) at s
  obtain ⟨p,j,b⟩ := simultaneous g R
  apply unique_count (P := M.carrier) (L := M.edges) (U := U) (Cross.single_count V p)
  intro x x₀
  have w := (e.mem _ _).mpr x₀
  obtain ⟨i,i₀,ai⟩ := (digit e _).mp (l.2 _ w).1
  have v := (digit_mem M t g ((product_entry y _ _).mpr ⟨x₀,i₀⟩)).mp
    (show (Ext g).mem (e.j (V.ordered x i)) (g.name τ) from by
      rw [e.ordered]
      change (Ext g).atPair (g.name τ) (e.j x) (e.j i)
      rw [ai]
      exact (l.2 _ w).2)
  obtain ⟨q,u,k⟩ := v
  obtain ⟨r,a,d⟩ := (b _ i₀).mp ⟨q,u,(s.2 _ _ i₀ ((M.valid _).mpr (g.valid _ u))).mpr ⟨_,_,x₀,rfl,k⟩⟩
  have rp := ((M.edge _ _).mp a)
  have r₀ := (M.valid _).mpr rp.2.1
  obtain ⟨x',_,x'₀,rfl,d'⟩ := (s.2 _ _ i₀ r₀).mp d
  have aux (z') (m' : V.mem z' X) (v' : HasValue V M.carrier M.edges U z' i p) : z' = x := by
    have val := (positive_graph M g y t m' i₀).mpr ⟨_,j,v'⟩
    exact e.inj _ _ (z _ _ ((e.mem _ _).mpr m') w ((map_at l val).trans ai))
  have z' : HasValue V M.carrier M.edges U x' i p :=
    ⟨_,rfl,(M.valid _).mpr (g.valid _ j),_,r₀,d',a⟩
  obtain rfl := aux _ x'₀ z'
  exact ⟨_,p,i₀,(V.laws.pair_spec _ _ _).mpr (.inl rfl),z',aux⟩

end IU13B2.Dyadic.InternalTree.Rise
