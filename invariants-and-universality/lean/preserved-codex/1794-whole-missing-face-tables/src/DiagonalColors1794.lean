import PartitionCatalogue1794

/-! An internal diagonal against an alleged cofinal assignment on the
nonempty pieces of a ground partition. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

def Support (C K F Y : Obj.{u}) :=
  ∀ y, y ∈ Y ↔ y ∈ K ∧ ∃ p ∈ C, pairSet p y ∈ F

theorem Ground.support (d : Ground V) (hc : C ∈ V) (hk : K ∈ V) (hf : F ∈ V) :
    ∃ Y ∈ V, Support C K F Y :=
  d.sep hk (fun y => ∃ p ∈ C, pairSet p y ∈ F) (by ground_formula)

def ReflectColor (C D E F y i z : Obj.{u}) :=
  ∃ W ∈ D, pairSet i W ∈ E ∧ ∀ p ∈ C, pairSet p y ∈ F → pairSet p z ∈ W

def Forbidden (C K D E F h y z : Obj.{u}) :=
  ∃ b ∈ K, pairSet y b ∈ h ∧ ∃ i ∈ b, ReflectColor C D E F y i z

def Escape (C K D E F h y z : Obj.{u}) :=
  ¬ Forbidden C K D E F h y z ∧ ∀ w ∈ z, Forbidden C K D E F h y w

theorem escape_congr : Compatible (Escape C K D E F h) := by
  intro x y z w ex ey a
  simpa only [Escape,Forbidden,ReflectColor,PSet.Mem.congr_right ey,
    PSet.Mem.congr_left (pairSet_congr ex (.refl _)),
    PSet.Mem.congr_left (pairSet_congr (.refl _) ex),
    PSet.Mem.congr_left (pairSet_congr (.refl _) ey)] using a

theorem Catalogue.escape (c : Catalogue V C R K D E) (d : Ground V)
    (ord : OrdinalDomain K) (init : SetInitial V K)
    (hc : C ∈ V) (hf : F ∈ V) (hy : Y ∈ V) (sup : Support C K F Y)
    (one : SingleOn Y K h) (y : Obj.{u}) (yY : y ∈ Y) :
    ∃ z ∈ K, Escape C K D E F h y z := by
  have hk := c.colors
  have hd := c.parts
  have he := c.listing
  have yv := d.trans hy yY
  obtain ⟨_,p,hp,py⟩ := (sup _).mp yY
  have ne : ∃ z ∈ K, ¬Forbidden C K D E F h y z := by
    by_contra! all
    have nk : ∃ z ∈ K, True := ⟨_,((sup _).mp yY).1,trivial⟩
    obtain ⟨_,hk',_⟩ := nk
    obtain ⟨b,hb,yb,_⟩ := all _ hk'
    apply init b hb
    apply d.map_bound (d.trans hk hb) hk (ReflectColor C D E F y)
    · unfold Binary ReflectColor; ground_formula
    · intro i a j b ei ea h
      simpa only [ReflectColor,PSet.Mem.congr_left (pairSet_congr ei (.refl _)),
        PSet.Mem.congr_left (pairSet_congr (.refl _) ea)] using h
    · rintro i hi a ha z hz ⟨W,hw,iw,u⟩ ⟨T,ht,it,v⟩
      have eq := (c.func.2 _ (ord.trans hb hi)).2 _ hw _ ht iw it
      exact (c.part d hw).2.1.1 _ hp _ ha _ hz (u _ hp py)
        ((PSet.Mem.congr_right eq).mpr (v _ hp py))
    · intro z hz
      obtain ⟨s,hs,ys,i,hi,m⟩ := all _ hz
      exact ⟨i,(PSet.Mem.congr_right (one _ yY _ hb _ hs yb ys)).mpr hi,m⟩
  obtain ⟨z,⟨hz,u⟩,hm⟩ := PSet.mem_wf.has_min
    {z : Obj.{u} | z ∈ K ∧ ¬Forbidden C K D E F h y z} ne
  exact ⟨_,hz,u,fun _ hw => Classical.byContradiction fun hn => hm _ ⟨ord.trans hz hw,hn⟩ hw⟩

theorem escape_unique (ord : OrdinalDomain K) (hx : x ∈ K) (hz : z ∈ K)
    (f : Escape C K D E F h y x) (f' : Escape C K D E F h y z) : x.Equiv z := by
  rcases ord.linear x hx z hz with l|l|l
  · exact (f.1 (f'.2 _ l)).elim
  · exact l
  · exact (f'.1 (f.2 _ l)).elim

end IU1794.Extension.Internal.Ordinary.Total
end
