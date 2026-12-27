import FiniteFunctions1794

/-! A ground bound on the full space of finite argument tuples, without a new-ordinal assumption about the face keys. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {I : Type (u+1)} [Finite I] {v : I → Obj.{u}}

theorem SingularData.finite_domain (s : SingularData V K M) (e : Enumeration a v) :
    ¬Cofinal V a K := by
  classical
  let := Fintype.ofFinite I
  rintro ⟨_,_,fn,h⟩
  choose f hf u using fun i => (fn.2 _ (e.inside i)).1
  obtain ⟨i,hi,t⟩ := s.finite_bound Finset.univ f hf
  obtain ⟨_,hx,_,hy,xy,iy⟩ := h _ hi
  obtain ⟨j,ej⟩ := (e.all _).mp hx
  have ey := (fn.2 _ (e.inside j)).2 _ hy _ (hf j)
    ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp xy) (u j)
  exact PSet.mem_wf.irrefl.irrefl i ((s.ordinal.element hi).trans
    ((PSet.Mem.congr_left ey).mpr (t _ (Finset.mem_univ j))) iy)

def Reindexed (a K i h z F : Obj.{u}) :=
  ∀ x ∈ a, ∀ y ∈ K, pairSet x y ∈ F ↔ ∃ j ∈ i, pairSet j x ∈ h ∧ pairSet j y ∈ z

theorem Ground.tuple_bound (d : Ground V) (s : SingularData V K M) (q : GroundPower V K Q)
    (ho : omegaCode ∈ K) (ha : a ∈ V) (e : Enumeration a v)
    (hs : S ∈ V) (p : ∀ f, f ∈ S ↔ SetFunction a K f) : SetAtMost V S K := by
  have hk := s.ground
  obtain ⟨i,hi,w,r⟩ := level_of_finite I
  have ik := s.ordinal.trans ho hi
  have iv := d.trans hk ik
  obtain ⟨Z,hz,m,all⟩ := d.count_sequences s q ik (s.finite_domain r)
  obtain ⟨h,hh,fn,g⟩ := d.graph_of_values iv ha r v e.inside
  refine d.compose hs hz hk ?_ m
  apply d.map_bound hz hs (Reindexed a K i h)
  · unfold Binary Reindexed
    simp only [iff_iff_implies_and_implies]
    ground_formula
  · intro x y z t ex ey f
    simpa only [Reindexed,PSet.Mem.congr_right ex,PSet.Mem.congr_right ey] using f
  · intro _ _ _ hf _ ht u v
    exact fn_ext ((p _).mp hf) ((p _).mp ht)
      (fun _ hx _ hy => (v _ hx _ hy).mpr ∘ (u _ hx _ hy).mp)
  · intro F hF
    have f := (p _).mp hF
    choose y hy u using fun j => (f.2 _ (e.inside j)).1
    obtain ⟨z,hz',zfn,t⟩ := d.graph_of_values iv hk r y hy
    refine ⟨_,all _ hz' zfn,fun x hx b hb => ?_⟩
    constructor
    · intro m
      obtain ⟨j,ex⟩ := (e.all _).mp hx
      have eb := (f.2 _ (e.inside j)).2 _ (hy j) _ hb (u j)
        ((PSet.Mem.congr_left (pairSet_congr ex (.refl _))).mp m)
      exact ⟨_,r.inside j,(PSet.Mem.congr_left (pairSet_congr (.refl _) ex)).mpr (g j),
        (PSet.Mem.congr_left (pairSet_congr (.refl _) eb)).mp (t j)⟩
    · rintro ⟨_,hj,p₁,p₂⟩
      obtain ⟨j,ej⟩ := (r.all _).mp hj
      have ex := (fn.2 _ (r.inside j)).2 _ (e.inside j) _ hx (g j)
        ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp p₁)
      have eb := (zfn.2 _ (r.inside j)).2 _ (hy j) _ hb (t j)
        ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp p₂)
      exact (PSet.Mem.congr_left (pairSet_congr ex eb)).mp (u j)

end IU1794.Extension.Internal.Ordinary.Total
end
