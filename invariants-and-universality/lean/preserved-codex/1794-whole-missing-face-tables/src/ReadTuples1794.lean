import ReadIndices1794

/-! Apply the index-reading graph coordinatewise to every finite tuple, simultaneously in the extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

def PushTuple (a K F t r : Obj.{u}) :=
  ∀ i ∈ a, ∀ x ∈ K, ∀ y ∈ K, pairSet i x ∈ t → pairSet i y ∈ r → pairSet x y ∈ F

theorem PushTuple.unique (u : PushTuple a K F t r) (v : PushTuple a K F t s)
    (fn : SetFunction K K F) (ft : SetFunction a K t) (fr : SetFunction a K r)
    (fs : SetFunction a K s) : r.Equiv s := by
  apply fn_ext fr fs
  intro i hi y hy iy
  obtain ⟨_,hx,ix⟩ := (ft.2 _ hi).1
  obtain ⟨_,hz,iz⟩ := (fs.2 _ hi).1
  have eq := (fn.2 _ hx).2 _ hz _ hy (v _ hi _ hx _ hz ix iz) (u _ hi _ hx _ hy ix iy)
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mp iz

theorem Bound.pushTest (l : Bound V C R g e k T S) :
    Test V C g T k (fun v => ∃ u ∈ v 0, ∃ t ∈ u, ∃ r ∈ u,
      (v 0).Equiv (pairSet t r) ∧ PushTuple (v 1) (v 2) (v 3) t r) :=
  l.someTest 0 4 (l.someTest 4 5 (l.someTest 4 6 (l.andTest (l.pairTest 0 5 6)
    (l.allTest 1 7 (l.allTest 2 8 (l.allTest 2 9 (l.impTest (l.edgeTest 5 7 8)
      (l.impTest (l.edgeTest 6 7 9) (l.edgeTest 3 8 9)))))))))

theorem Producer.tuple_graph {I : Type (u+1)} [Finite I] {v : I → Obj.{u}}
    (p : Producer V C R g e k) (ha : a ∈ V) (en : Enumeration a v) (hk : K ∈ V)
    (hs : S ∈ V) (args : ∀ t, t ∈ S ↔ SetFunction a K t)
    (hf : F ∈ byNames V C g) (fn : SetFunction K K F) :
    ∃ H ∈ byNames V C g, SetFunction S S H ∧ ∀ t ∈ S, ∀ r ∈ S,
      pairSet t r ∈ H ↔ PushTuple a K F t r := by
  have old := PSet.subset_iff.mp p.old
  obtain ⟨_,ht,m⟩ := p.context.products (old hs) (old hs)
  obtain ⟨H,hh,b⟩ := p.context.select ht (old ha) (old hk) hf hf _ (fun L => L.pushTest)
  have eq (t) (tu : t ∈ S) (r) (ru : r ∈ S) :
      pairSet t r ∈ H ↔ PushTuple a K F t r := by
    constructor
    · intro h
      obtain ⟨_,_,x,_,y,_,e',u⟩ := ((b _).mp h).2
      obtain ⟨ex,ey⟩ := groundPair_inj e'
      change PushTuple a K F x y at u
      simpa only [PushTuple,PSet.Mem.congr_right ex,PSet.Mem.congr_right ey] using u
    · obtain ⟨_,hu,h₁,h₂⟩ := both t r
      exact fun s => (b _).mpr ⟨(m _).mpr ⟨_,tu,_,ru,.refl _⟩,_,hu,_,h₁,_,h₂,.refl _,s⟩
  refine ⟨_,hh,⟨fun _ h => (m _).mp ((b _).mp h).1,fun t tu => ⟨?_,?_⟩⟩,eq⟩
  · have ft := (args _).mp tu
    choose x hx tx using fun i => (ft.2 _ (en.inside i)).1
    choose y hy xy using fun i => (fn.2 _ (hx i)).1
    obtain ⟨r,_,fr,u⟩ := p.context.d.graph_of_values ha hk en y hy
    have ru := (args _).mpr fr
    refine ⟨_,ru,(eq _ tu _ ru).mpr fun i hi w hw z hz iw iz => ?_⟩
    obtain ⟨j,ej⟩ := (en.all _).mp hi
    have ew := (ft.2 _ (en.inside j)).2 _ (hx j) _ hw (tx j)
      ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp iw)
    have ez := (fr.2 _ (en.inside j)).2 _ (hy j) _ hz (u j)
      ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp iz)
    exact (PSet.Mem.congr_left (pairSet_congr ew ez)).mp (xy j)
  · exact fun _ hu _ hv a b => ((eq _ tu _ hu).mp a).unique ((eq _ tu _ hv).mp b) fn
      ((args _).mp tu) ((args _).mp hu) ((args _).mp hv)

end IU1794.Extension.Internal.Ordinary.Total
end
