import DiagonalColors1794

/-! The support of any ground deciding row cannot carry even a partial
cofinal function to K. All recolorings and regularizations are in V. -/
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

theorem Context.recolor (l : Context V C R g e k) (hk : K ∈ V)
    (hf : F ∈ V) (dec : Deciding C R K F) (hy : Y ∈ V) (sup : Support C K F Y)
    (hz : Z ∈ V) (fn : SetFunction Y K Z) :
    ∃ W ∈ V, Partition C R K W ∧ ∀ y ∈ Y, ∀ z ∈ K, pairSet y z ∈ Z →
      ∀ p ∈ C, pairSet p y ∈ F → pairSet p z ∈ W := by
  let m (p z : Obj.{u}) := ∃ y ∈ Y, pairSet p y ∈ F ∧ pairSet y z ∈ Z
  have fm : Binary V m := by unfold Binary m; ground_formula
  have ex : Compatible m := by
    intro p z q w e' t h
    simpa only [m,PSet.Mem.congr_left (pairSet_congr e' (.refl _)),
      PSet.Mem.congr_left (pairSet_congr (.refl _) t)] using h
  obtain ⟨U,hu,_,r⟩ := l.d.relation l.c hk _ fm ex
  have du : Deciding C R K U := by
    refine ⟨?_,?_,?_⟩
    · intro p hp a ha b hb u v
      obtain ⟨y,hy',py,ya⟩ := (r _ hp _ ha).mp u
      obtain ⟨z,hz',pz,zb⟩ := (r _ hp _ hb).mp v
      have eq := dec.1 _ hp _ ((sup _).mp hy').1 _ ((sup _).mp hz').1 py pz
      exact (fn.2 _ hy').2 _ ha _ hb ya
        ((PSet.Mem.congr_left (pairSet_congr eq (.refl _))).mpr zb)
    · intro p hp a ha u q hq le
      obtain ⟨y,hy',py,ya⟩ := (r _ hp _ ha).mp u
      exact (r _ hq _ ha).mpr ⟨_,hy',dec.2.1 _ hp _ ((sup _).mp hy').1 py _ hq le,ya⟩
    · intro p hp
      obtain ⟨q,hq,le,y,hyk,qy⟩ := dec.2.2 _ hp
      have yy := (sup _).mpr ⟨hyk,_,hq,qy⟩
      obtain ⟨_,ha,ya⟩ := (fn.2 _ yy).1
      exact ⟨_,hq,le,_,ha,(r _ hq _ ha).mpr ⟨_,yy,qy,ya⟩⟩
  obtain ⟨_,hw,w,_,sub⟩ := l.regularize hk hu du
  exact ⟨_,hw,w,fun _ h₁ _ h₂ h₃ _ h₄ h₅ =>
    sub _ h₄ _ h₂ ((r _ h₄ _ h₂).mpr ⟨_,h₁,h₅,h₃⟩)⟩

set_option maxHeartbeats 1600000 in
theorem Context.bounded_support (l : Context V C R g e k) (c : Catalogue V C R K D E)
    (ord : OrdinalDomain K) (init : SetInitial V K)
    (hf : F ∈ V) (dec : Deciding C R K F) (hy : Y ∈ V) (sup : Support C K F Y)
    (hh : h ∈ V) (one : SingleOn Y K h) :
    ¬ ∀ i ∈ K, ∃ y ∈ Y, ∃ b ∈ K, pairSet y b ∈ h ∧ i ∈ b := by
  intro co
  have hc := l.c
  have hk := c.colors
  have hd := c.parts
  have he := c.listing
  have fm : Binary V (Escape C K D E F h) := by
    unfold Binary Escape Forbidden ReflectColor
    ground_formula
  obtain ⟨Z,hz,z,m⟩ := l.d.relation hy hk _ fm escape_congr
  have fn : SetFunction Y K Z := by
    refine ⟨z,fun y yY => ⟨?_,fun _ ha _ hb a b =>
      escape_unique ord ha hb ((m _ yY _ ha).mp a) ((m _ yY _ hb).mp b)⟩⟩
    obtain ⟨_,hw,u⟩ := c.escape l.d ord init hc hf hy sup one _ yY
    exact ⟨_,hw,(m _ yY _ hw).mpr u⟩
  obtain ⟨W,hw,w,r⟩ := l.recolor hk hf dec hy sup hz fn
  have wd := (c.exact _ hw).mpr w
  obtain ⟨i,hi,iw⟩ := c.onto _ wd
  obtain ⟨y,yY,b,hb,yb,ib⟩ := co i hi
  obtain ⟨_,ha,ya⟩ := (fn.2 _ yY).1
  exact ((m _ yY _ ha).mp ya).1 ⟨_,hb,yb,_,ib,_,wd,iw,r _ yY _ ha ya⟩

def Cofinal (V M K : Obj.{u}) :=
  ∃ t ∈ V, SetFunction M K t ∧ ∀ i ∈ K, ∃ x ∈ M, ∃ b ∈ K, pairSet x b ∈ t ∧ i ∈ b

theorem Context.narrow (l : Context V C R g e k) (c : Catalogue V C R K D E)
    (ord : OrdinalDomain K) (init : SetInitial V K) (hm : M ∈ V) (co : Cofinal V M K)
    (hf : F ∈ V) (dec : Deciding C R K F) (hy : Y ∈ V) (sup : Support C K F Y) :
    ¬SetAtMost V M Y := by
  rintro ⟨a,ha,u,v⟩
  obtain ⟨t,ht,fn,s⟩ := co
  have fm : Binary V (fun y b => ∃ x ∈ M, pairSet y x ∈ a ∧ pairSet x b ∈ t) := by
    unfold Binary; ground_formula
  obtain ⟨h,hh,_,r⟩ := l.d.relation hy c.colors _ fm (by
    intro p q i j ep eq hx
    simpa only [PSet.Mem.congr_left (pairSet_congr ep (.refl _)),
      PSet.Mem.congr_left (pairSet_congr (.refl _) eq)] using hx)
  refine l.bounded_support c ord init hf dec hy sup hh ?_ ?_
  · intro y yY b hb z hz i j
    obtain ⟨_,hx,yx,xb⟩ := (r _ yY _ hb).mp i
    obtain ⟨_,hx',yx',xz⟩ := (r _ yY _ hz).mp j
    exact (fn.2 _ hx).2 _ hb _ hz xb ((PSet.Mem.congr_left
      (pairSet_congr (u _ yY _ hx _ hx' yx yx') (.refl _))).mpr xz)
  · intro i hi
    obtain ⟨_,hx,_,hb,xb,ib⟩ := s _ hi
    obtain ⟨_,yy,yx⟩ := v _ hx
    exact ⟨_,yy,_,hb,(r _ yy _ hb).mpr ⟨_,hx,yx,xb⟩,ib⟩

end IU1794.Extension.Internal.Ordinary.Total
end
