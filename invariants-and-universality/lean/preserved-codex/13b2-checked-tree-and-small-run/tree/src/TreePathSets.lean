import TreeThrough
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment

structure PathOps (V : ZFCModel.{0}) (U : V.obj) : Prop extends Operations V U where
  paths : ∀ {X T E}, V.mem X U → V.mem T U → V.mem E U →
    ∃ Y, V.mem Y U ∧ ∀ z, V.mem z Y ↔ V.mem z X ∧ Paths V V.omega T E z
  append : ∀ {Y}, V.mem Y U → ∃ L, V.mem L U ∧ V.Rel Y Y L (Append V)

theorem regular_paths (h : Universe V k χ H) (ω : V.mem V.omega H) : PathOps V H := by
  have o := regular_ops h ω
  refine ⟨o,?_,?_⟩
  · intro X T E m _ _
    obtain ⟨_,v⟩ := V.cut X (push V.omega (push T (V.env E)))
      (fun s => Paths V (s 1) (s 2) (s 3) (s 0)) (dPaths V 1 2 3 0)
    exact ⟨_,h.subset m (fun _ x => ((v _).mp x).1),v⟩
  intro Y y
  obtain ⟨_,i,k⟩ := o.product y y
  obtain ⟨_,r⟩ := V.relate Y Y (V.env Y) (fun s => Append V (s 0) (s 1)) (dAppend V 0 1)
  exact ⟨_,h.subset i (fun _ x => (k _).mpr (r.1 _ x)),r⟩

theorem paths (h : PathOps V U) (t : V.mem T U) (e : V.mem E U) (c : Count V T) :
    ∃ Y L, V.mem Y U ∧ V.mem L U ∧ Trie V T E Y L ∧ Count V Y ∧ Count V L := by
  have r := V.refl_bound V.omega
  obtain ⟨_,u,i⟩ := h.product h.omega t
  have a := StemCode.count_product i r c
  obtain ⟨B,b,p⟩ := h.finiteSets u a
  have n := StemCode.finite_subsets a (fun _ m => (p _).mp m)
  obtain ⟨_,v,q⟩ := h.product h.omega b
  obtain ⟨Y,y,d⟩ := h.paths v t e
  obtain ⟨L,l,g⟩ := h.append y
  have j : Count V Y := ZFCModel.trans (sub_bound fun _ m => ((d _).mp m).1)
    (StemCode.count_product q r n)
  obtain ⟨_,z⟩ := V.cartesian Y Y
  have c₀ : Count V L := ZFCModel.trans (sub_bound fun _ m => (z _).mpr (g.1 _ m))
    (StemCode.count_product z j j)
  refine ⟨_,_,y,l,⟨?_,g⟩,j,c₀⟩
  intro w
  rw [d,paths_iff]
  refine and_iff_right_of_imp ?_
  rintro ⟨n,f,rfl,n₀,m,_⟩
  have r₀ := V.laws.infinity.1.2 _ n₀
  apply (q _).mpr
  refine ⟨_,_,n₀,(p _).mpr ⟨?_,finite_map r₀ m⟩,rfl⟩
  intro z w
  obtain ⟨_,x,rfl⟩ := m.1 _ w
  exact (i _).mpr ⟨_,_,small r₀ _ x,(m.2 _ x).1,rfl⟩

end IU13B2.Dyadic.InternalTree
