import AllAxes1794

/-! Projection graphs identify the actual coordinate sets of every product in the original ground. -/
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

def Coordinates.axesIn (c : Coordinates X) (V Θ : Obj.{u}) :=
  ∀ i, ∃ A ∈ V, ∃ v : X i → Obj.{u}, Enumeration A v ∧ SetAtMost V A Θ ∧
    ∃ F ∈ V, SetFunction c.nodes A F ∧ ∀ x : Tuple X, pairSet (c.site x) (v (x i)) ∈ F

theorem Ground.graph_projection (d : Ground V) (hn : l₀.nodes ∈ V)
    (ha : a ∈ V) (i : I) {v : X i → Obj.{u}} (t : Enumeration a v)
    (p : Obj.{u} → Obj.{u} → Prop) (fm : Binary V p) (ex : Compatible p)
    (eq : ∀ x : Tuple X, ∀ z ∈ a, p (l₀.site x) z ↔ z.Equiv (v (x i))) :
    ∃ F ∈ V, SetFunction l₀.nodes a F ∧ ∀ x : Tuple X, pairSet (l₀.site x) (v (x i)) ∈ F := by
  obtain ⟨_,hf,h,u⟩ := d.relation hn ha _ fm ex
  have edge (x : Tuple X) := (u _ (l₀.node.inside x) _ (t.inside (x i))).mpr
    ((eq _ _ (t.inside _)).mpr (.refl _))
  refine ⟨_,hf,⟨h,fun x hx => ?_⟩,edge⟩
  obtain ⟨y,e⟩ := (l₀.node.all _).mp hx
  refine ⟨⟨_,t.inside (y i),(PSet.Mem.congr_left (pairSet_congr e (.refl _))).mpr (edge y)⟩,
    fun _ hz _ hw a b => ?_⟩
  exact ((eq _ _ hz).mp (ex e (.refl _) ((u _ hx _ hz).mp a))).trans
    ((eq _ _ hw).mp (ex e (.refl _) ((u _ hx _ hw).mp b))).symm

theorem Ground.more_projections (d : Ground V) (h : l₀.axesIn V Θ) (ne : ¬a.Equiv b)
    (hs : l₀.nodes ∈ V) (hy : Y ∈ V) (le : SetAtMost V Y Θ) :
    (extendCodes l₀ Y ne).axesIn V Θ := by
  have hn := d.cartesian_in hs hy (extend_cart l₀ Y ne)
  rintro (_|i)
  · refine ⟨_,hy,_,repr_enum Y,le,d.graph_projection (l₀ := extendCodes l₀ Y ne)
      hn hy none (repr_enum Y) (fun x z => ∃ u ∈ l₀.nodes, x.Equiv (pairSet u z)) ?_ ?_ ?_⟩
    · unfold Binary;ground_formula
    · rintro _ _ _ _ ex ey ⟨_,ht,m⟩
      exact ⟨_,ht,ex.symm.trans (m.trans (pairSet_congr (.refl _) ey))⟩
    · exact fun x _ _ => ⟨fun ⟨_,_,e⟩ => (groundPair_inj e).2.symm,
        fun e => ⟨_,l₀.node.inside (front x),pairSet_congr (.refl _) e.symm⟩⟩
  · obtain ⟨A,ha,v,t,m,F,hf,fn,u⟩ := h i
    let p (x z : Obj.{u}) := ∃ w ∈ l₀.nodes, ∃ y ∈ Y,
      x.Equiv (pairSet w y) ∧ pairSet w z ∈ F
    refine ⟨_,ha,v,t,m,d.graph_projection (l₀ := extendCodes l₀ Y ne)
      hn ha (some i) t p ?_ ?_ ?_⟩
    · unfold Binary p;ground_formula
    · rintro _ _ _ _ ex ey ⟨_,ht,_,hy,e,a⟩
      exact ⟨_,ht,_,hy,ex.symm.trans e,
        (PSet.Mem.congr_left (pairSet_congr (.refl _) ey)).mp a⟩
    · intro x z hz
      constructor
      · rintro ⟨_,_,_,_,e,m⟩
        exact (fn.2 _ (l₀.node.inside (front x))).2 _ hz _ (t.inside _)
          ((PSet.Mem.congr_left (pairSet_congr (groundPair_inj e).1 (.refl _))).mpr m) (u _)
      · exact fun e => ⟨_,l₀.node.inside (front x),_,repr_mem (C := Y) (R := Y) (x none),
          .refl _,(PSet.Mem.congr_left (pairSet_congr (.refl _) e)).mpr (u _)⟩

end IU1794.Extension.Internal.Ordinary.Total
end
