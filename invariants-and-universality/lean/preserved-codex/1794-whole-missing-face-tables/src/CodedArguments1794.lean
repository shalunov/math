import Coordinates1794

/-! Interpret the finite projection arguments on arbitrary faithful ground codes. -/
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
theorem coords_match_iff (x : Tuple X) :
    MatchFaces (keys I) l₀.ports K l₀.edges F (l₀.site x) t ↔
    l₀.matchesAt K F t x := by
  constructor
  · intro h i
    obtain ⟨_,_,r,_,hb,u,v⟩ := h _ ((keys_enum _).inside i)
    exact ⟨_,hb,(PSet.Mem.congr_left (pairSet_congr ((l₀.edge x i _).mp r)
      (.refl _))).mp u,v⟩
  · intro h i hi
    obtain ⟨j,e⟩ := ((keys_enum _).all _).mp hi
    obtain ⟨_,hb,u,v⟩ := h j
    exact ⟨_,l₀.port.inside (tag X x j),(PSet.Mem.congr_left
      (pairSet_congr (pairSet_congr (.refl _) e) (.refl _))).mpr
      ((l₀.edge x j _).mpr (.refl _)),_,hb,u,
      (PSet.Mem.congr_left (pairSet_congr e (.refl _))).mpr v⟩

theorem Ground.coded_arguments [Nontrivial I] [Finite I] (d : Ground V)
    (hi : keys I ∈ V) (ht : l₀.ports ∈ V) (hx : l₀.nodes ∈ V)
    (he : l₀.edges ∈ V) (hk : K ∈ V) (o : OrdinalDomain K)
    (small : SetAtMost V l₀.ports K)
    (ha : a ∈ V) (args : ∀ t, t ∈ a ↔ SetFunction (keys I) K t) :
    ∃ F ∈ V, SetFunction l₀.ports K F ∧ ∃ H ∈ V,
      SingleOn a l₀.nodes H ∧ ∀ x : Tuple X, ∃ t ∈ a,
        pairSet t (l₀.site x) ∈ H ∧ l₀.matchesAt K F t x := by
  obtain ⟨F,hf,fn,inj⟩ := d.assignment hk o ht small
  let m (t z : Obj.{u}) := MatchFaces (keys I) l₀.ports K l₀.edges F z t
  have fm : Binary V m := by unfold Binary m MatchFaces tag3; ground_formula
  have ext : Compatible m := by
    intro x y z w ex ey h
    simpa only [m,MatchFaces,tag3,PSet.Mem.congr_right ex,
      PSet.Mem.congr_left (pairSet_congr (pairSet_congr ey (.refl _)) (.refl _))] using h
  obtain ⟨H,hh,_,r⟩ := d.relation ha hx _ fm ext
  refine ⟨_,hf,fn,_,hh,?_,?_⟩
  · intro t ht' y hy z hz u v
    obtain ⟨x,ey⟩ := (l₀.node.all _).mp hy
    obtain ⟨w,ez⟩ := (l₀.node.all _).mp hz
    have l := coords_match_iff x |>.mp (ext (.refl _) ey ((r _ ht' _ hy).mp u))
    have j := coords_match_iff w |>.mp (ext (.refl _) ez ((r _ ht' _ hz).mp v))
    have eq : x = w := by
      apply l₀.separates
      intro i
      obtain ⟨_,hb,b,tb⟩ := l i
      obtain ⟨_,hc,c,tc⟩ := j i
      have bc := (((args t).mp ht').2 _ ((keys_enum _).inside i)).2 _ hb _ hc tb tc
      exact inj _ hc _ (l₀.port.inside _) _ (l₀.port.inside _)
        ((PSet.Mem.congr_left (pairSet_congr (.refl _) bc)).mp b) c
    subst w
    exact ey.trans ez.symm
  · intro x
    choose b hb u using fun i => (fn.2 _ (l₀.port.inside (tag X x i))).1
    obtain ⟨t,_,f,v⟩ := d.graph_of_values hi hk (keys_enum _) b hb
    have ta := (args _).mpr f
    have h : l₀.matchesAt K F t x := fun i => ⟨_,hb i,u i,v i⟩
    exact ⟨_,ta,(r _ ta _ (l₀.node.inside _)).mpr ((coords_match_iff x).mpr h),h⟩



end IU1794.Extension.Internal.Ordinary.Total
end
