import FirstAxis1794

/-! Construct the ground axes at every positive finite arity by taking the previous site set as the domain of the new function axis. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1632
variable {I : Type (u+1)} {X : I → Type (u+1)} {s₀ : Spaces.{u}}
variable {l₀ : Coordinates X}
variable {Θ : Obj.{u}}

theorem Weighted.next [Finite I] (t : Weighted V M Θ l₀) (d : Ground V)
    (s : SingularData V K M) (cf : ∀ y ∈ M, ¬Cofinal V y K)
    (ho : omegaCode ∈ K) (b : BethOmega V M Θ) :
    ∃ Y ∈ V, FullFunctions V l₀.nodes M Y ∧
      ∃ v ∈ K, ∃ ne : ¬M.Equiv v, Weighted V M Θ (extendCodes l₀ Y ne) := by
  have hm := d.trans s.ground s.short
  obtain ⟨v,hv,ne⟩ := s.two
  have vv := d.trans s.ground hv
  obtain ⟨Y,hy,p⟩ := d.functions t.nodes hm
  obtain ⟨x⟩ := t.point
  have add := extend_cart l₀ Y ne
  have n := d.cartesian_in t.nodes hy add
  have m := b.function_size d t.nodes t.small hy p
  obtain ⟨ht,ot,_,_⟩ := b.properties d
  obtain ⟨_,hw,w,u⟩ := t.height
  refine ⟨_,hy,p,_,hv,ne,n,d.ports_in x ne hm vv t.nodes t.ports hy,
    d.extend_edges x ne (d.trans s.ground ho) hm vv t.nodes t.ports t.edges hy,
    ?_,b.times d t.nodes hy t.small m n add,?_,d.raise_weight s cf ne hm vv x
      t.nodes t.ports hy p hw w u⟩
  · obtain ⟨_,hi⟩ := s.nonempty
    obtain ⟨_,hf,fn,_⟩ := d.constant_graph t.nodes (d.trans hm hi) hi
    obtain ⟨q,_⟩ := repr_all Y ((p _ hf).mpr fn)
    exact ⟨append x q⟩
  · rintro (_|i)
    · exact ⟨_,hy,_,repr_enum Y,m.to_le d ht ot hy⟩
    · exact t.axes i

theorem Ground.all_axes (d : Ground V) (s : SingularData V K M)
    (cf : ∀ y ∈ M, ¬Cofinal V y K) (ho : omegaCode ∈ K) (b : BethOmega V M Θ)
    (n : ℕ) :
    ∃ (I : Type (u+1)) (_ : Fintype I) (X : I → Type (u+1)) (c : Coordinates X),
      Fintype.card I = n+1 ∧ Weighted V M Θ c := by
  induction n with
  | zero =>
    exact ⟨PUnit,inferInstance,_,_,by simp,d.first_axis s cf ho b⟩
  | succ n ih =>
    obtain ⟨I,f,X,c,e',w⟩ := ih
    obtain ⟨Y,_,_,_,_,ne,h⟩ := w.next d s cf ho b
    exact ⟨Option I,inferInstance,_,extendCodes c Y ne,by rw [Fintype.card_option,e'],h⟩

theorem Weighted.face_size [Finite I] (t : Weighted V M Θ l₀) (d : Ground V)
    (s : SingularData V K M) (ho : omegaCode ∈ K) (bound : Θ ∈ K) :
    SetAtMost V l₀.ports K := by
  have hi : keys I ∈ V := d.positions (d.trans s.ground ho)
  obtain ⟨x⟩ := t.point
  obtain ⟨_,hp,pr⟩ := d.product t.nodes hi
  have m := s.multiply d t.nodes hi (t.small.increase s.ordinal bound)
    (s.finite_short d ho hi (keys_enum _)) hp pr
  exact d.compose t.ports hp s.ground (d.port_bound x t.ports t.edges hp pr)
    (m.to_le d s.ground s.ordinal hp)

end IU1794.Extension.Internal.Ordinary.Total
end
