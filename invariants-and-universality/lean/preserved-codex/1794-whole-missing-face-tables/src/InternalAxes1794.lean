import AxisGraphs1794

/-! Actual coordinate graphs and the cardinal bounds on each coordinate are inherited in the same hereditary-name extension. -/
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

theorem Ground.ordinary_axes (d : Ground V) (s : SingularData V K M)
    (cf : ∀ y ∈ M, ¬Cofinal V y K) (ho : omegaCode ∈ K) (b : BethOmega V M Θ)
    (n : ℕ) :
    ∃ (I : Type (u+1)) (_ : Fintype I) (X : I → Type (u+1)) (c : Coordinates X),
      Fintype.card I = n+1 ∧ Weighted V M Θ c ∧ c.axesIn V Θ := by
  obtain ⟨ht,ot,mt,_⟩ := b.properties d
  have hm := d.trans ht mt
  induction n with
  | zero =>
    refine ⟨PUnit,inferInstance,_,firstCodes M,by simp,d.first_axis s cf ho b,?_⟩
    rintro ⟨⟩
    have le := d.inclusion hm ht (PSet.subset_iff.mpr fun _ h => ot.trans mt h)
    refine ⟨_,hm,_,repr_enum M,le,d.graph_projection (l₀ := firstCodes M) hm hm
      PUnit.unit (repr_enum M) (fun x y => y.Equiv x) ?_ ?_ ?_⟩
    · unfold Binary;ground_formula
    · exact fun _ _ _ _ ex ey e => ey.symm.trans (e.trans ex)
    · exact fun _ _ _ => Iff.rfl
  | succ n ih =>
    obtain ⟨I,f,X,c,e',w,u⟩ := ih
    obtain ⟨Y,hy,p,_,_,ne,t⟩ := w.next d s cf ho b
    have le := (b.function_size d w.nodes w.small hy p).to_le d ht ot hy
    exact ⟨Option I,inferInstance,_,extendCodes c Y ne,by rw [Fintype.card_option,e'],t,
      d.more_projections u ne w.nodes hy le⟩

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

theorem Producer.preserve_axes (p : Producer V C R g e k) (h : l₀.axesIn V Θ) :
    l₀.axesIn (byNames V C g) Θ := by
  have old := PSet.subset_iff.mp p.old
  intro i
  obtain ⟨_,ha,v,t,m,_,hf,u⟩ := h i
  exact ⟨_,old ha,v,t,p.old_bound m,_,old hf,u⟩

theorem Ground.named_axes (d : Ground V) (s : SingularData V K M)
    (cf : ∀ y ∈ M, ¬Cofinal V y K) (ho : omegaCode ∈ K) (b : BethOmega V M Θ)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (I : Type (u+1)) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type (u+1)) (c : Coordinates X),
      Fintype.card I = n ∧ Weighted V M Θ c ∧ c.axesIn V Θ := by
  obtain ⟨I,f,X,c,u,w,a⟩ := d.ordinary_axes s cf ho b (n-1)
  have r : Fintype.card I = n := by omega
  exact ⟨I,f,Fintype.one_lt_card_iff_nontrivial.mp (by omega),X,c,r,w,a⟩

end IU1794.Extension.Internal.Ordinary.Total
end
