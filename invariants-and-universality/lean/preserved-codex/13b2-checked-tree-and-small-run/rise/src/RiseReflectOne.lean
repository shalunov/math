import RiseThinCover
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

theorem chain_graph (o : OrderOn V Q L) (M : Presentation (internalOrder o))
    (f : Bank13B2.chain V Q L) : Bank13B2.chain V M.carrier M.edges := by
  intro A s d
  apply f _ (fun _ n => (M.valid _).mp (s _ n))
  rintro x y h k ⟨z,i,l,r⟩
  exact d _ _ h k ⟨_,(M.valid _).mpr i,(M.edge _ _).mpr ⟨i,(M.valid _).mp (s _ h),l⟩,
    (M.edge _ _).mpr ⟨i,(M.valid _).mp (s _ k),r⟩⟩

theorem reflect_one (M : Presentation O) (g : Generic O G)
    (c : Bank13B2.chain V M.carrier M.edges)
    (m : (extension M g).AtMost ((checkInclusion M g).j X) ((checkInclusion M g).j V.omegaOne)) :
    V.AtMost X V.omegaOne := by
  let e := checkInclusion M g
  obtain ⟨f,l,z⟩ := m
  obtain ⟨τ,rfl⟩ := as_name g f
  obtain ⟨Y,y⟩ := V.cartesian X V.omegaOne
  obtain ⟨U,t⟩ := Cross.digits M Y τ
  obtain ⟨A,a,h⟩ := thin_index (graph_order M) c (to_meets M g) X U
  apply unique_one (P := M.carrier) (L := M.edges) (U := U) a
  intro x x₀
  have w := (e.mem _ _).mpr x₀
  obtain ⟨i,i₀,ai⟩ := (e.members _ _).mp (l.2 _ w).1
  have entry (x) (k : V.mem x X) :
      Bank13B2.read V G U (V.ordered x i) ↔ (extension M g).atPair (g.name τ) (e.j x) (e.j i) := by
    unfold Sets.atPair
    rw [←e.ordered]
    exact (digit_mem M t g ((product_entry y _ _).mpr ⟨k,i₀⟩)).symm
  obtain ⟨q,b,b₀,d,d₀,r⟩ := h _ _ i₀ x₀ ((entry _ x₀).mpr (by rw [ai]; exact (l.2 _ w).2))
  have uniq (y') (j : V.mem y' X) (v : HasValue V M.carrier M.edges U y' i q) : y' = x := by
    obtain ⟨_,rfl,_,p,_,u,s⟩ := v
    have k := (entry _ j).mp ⟨_,g.weaker _ b _ ((M.edge _ _).mp s),u⟩
    exact e.inj _ _ (z _ _ ((e.mem _ _).mpr j) w ((map_at l k).trans ai))
  obtain rfl := uniq _ d₀ r
  exact ⟨_,_,i₀,b₀,r,uniq⟩

end IU13B2.Dyadic.InternalTree.Rise
