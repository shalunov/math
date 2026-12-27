import FaceIncidence1794

/-! Injective face labels produce a ground relation matching each argument tuple to at most one table entry. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1632
variable {I : Type (u+1)} [Nontrivial I] {X : I → Type (u+1)} {s₀ : Spaces.{u}}

def MatchFaces (I T K H F x t : Obj.{u}) :=
  ∀ i ∈ I, ∃ z ∈ T, tag3 x i z ∈ H ∧
    ∃ b ∈ K, pairSet z b ∈ F ∧ pairSet i b ∈ t

def Matches (X : I → Type (u+1)) (K F t : Obj.{u}) (x : Tuple X) :=
  ∀ i : I, ∃ b ∈ K, pairSet (Raw.label (tag X x i)) b ∈ F ∧ pairSet (Raw.label i) b ∈ t

theorem matches_iff (x : Tuple X) :
    MatchFaces (keys I) (keys (TaggedFace X)) K (faceEdges X) F (Raw.label (coord X x)) t ↔
    Matches X K F t x := by
  constructor
  · intro h i
    obtain ⟨_,_,r,_,hb,u,v⟩ := h _ ((keys_enum _).inside i)
    exact ⟨_,hb,(PSet.Mem.congr_left (pairSet_congr ((exact_edge x i _).mp r)
      (.refl _))).mp u,v⟩
  · intro h i hi
    obtain ⟨j,e⟩ := ((keys_enum _).all _).mp hi
    obtain ⟨_,hb,u,v⟩ := h j
    exact ⟨_,(keys_enum _).inside (tag X x j),(PSet.Mem.congr_left
      (pairSet_congr (pairSet_congr (.refl _) e) (.refl _))).mpr
      ((exact_edge x j _).mpr (.refl _)),_,hb,u,
      (PSet.Mem.congr_left (pairSet_congr e (.refl _))).mpr v⟩

theorem Ground.face_arguments [Finite I] (d : Ground V)
    (hi : keys I ∈ V) (ht : keys (TaggedFace X) ∈ V) (hx : keys (sites X) ∈ V)
    (he : faceEdges X ∈ V) (hk : K ∈ V) (o : OrdinalDomain K)
    (small : SetAtMost V (keys (TaggedFace X)) K)
    (ha : a ∈ V) (args : ∀ t, t ∈ a ↔ SetFunction (keys I) K t) :
    ∃ F ∈ V, SetFunction (keys (TaggedFace X)) K F ∧ ∃ H ∈ V,
      SingleOn a (keys (sites X)) H ∧ ∀ x : Tuple X, ∃ t ∈ a,
        pairSet t (Raw.label (coord X x)) ∈ H ∧ Matches X K F t x := by
  obtain ⟨F,hf,fn,inj⟩ := d.assignment hk o ht small
  let m (t z : Obj.{u}) := MatchFaces (keys I) (keys (TaggedFace X)) K (faceEdges X) F z t
  have fm : Binary V m := by unfold Binary m MatchFaces tag3; ground_formula
  have ext : Compatible m := by
    intro x y z w ex ey h
    simpa only [m,MatchFaces,tag3,PSet.Mem.congr_right ex,
      PSet.Mem.congr_left (pairSet_congr (pairSet_congr ey (.refl _)) (.refl _))] using h
  obtain ⟨H,hh,_,r⟩ := d.relation ha hx _ fm ext
  refine ⟨_,hf,fn,_,hh,?_,?_⟩
  · intro t ht' y hy z hz u v
    obtain ⟨x,ey⟩ := all_sites hy
    obtain ⟨w,ez⟩ := all_sites hz
    have l := matches_iff x |>.mp (ext (.refl _) ey ((r _ ht' _ hy).mp u))
    have j := matches_iff w |>.mp (ext (.refl _) ez ((r _ ht' _ hz).mp v))
    have eq : x = w := by
      apply face_separator
      intro i
      obtain ⟨_,hb,b,tb⟩ := l i
      obtain ⟨_,hc,c,tc⟩ := j i
      have bc := (((args t).mp ht').2 _ ((keys_enum _).inside i)).2 _ hb _ hc tb tc
      exact inj _ hc _ ((keys_enum _).inside _) _ ((keys_enum _).inside _)
        ((PSet.Mem.congr_left (pairSet_congr (.refl _) bc)).mp b) c
    subst w
    exact ey.trans ez.symm
  · intro x
    choose b hb u using fun i => (fn.2 _ ((keys_enum _).inside (tag X x i))).1
    obtain ⟨t,_,f,v⟩ := d.graph_of_values hi hk (keys_enum _) b hb
    have ta := (args _).mpr f
    have h : Matches X K F t x := fun i => ⟨_,hb i,u i,v i⟩
    exact ⟨_,ta,(r _ ta _ ((keys_enum _).inside _)).mpr ((matches_iff x).mpr h),h⟩

end IU1794.Extension.Internal.Ordinary.Total
end
