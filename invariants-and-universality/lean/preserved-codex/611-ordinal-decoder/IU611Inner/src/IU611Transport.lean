import IU611RealImages

/-! Well-foundedness descends, and the collapse map goes up by its
defining equation. Therefore presentations and their designated values
can be recovered inside the smaller model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M N : Sets.{u}} [zm : ZF M] [zn : ZF N]
variable (j : Inclusion N M)
variable {a b c d r f i x y t s : N.obj}

theorem wfDown (h : WF M (j.up d) (j.up r)) : WF N d r := by
  intro t sub ne
  obtain ⟨x,hx,m⟩ := h _ (j.sub.mpr sub) (fun e => ne (j.injective (e.trans j.empty.symm)))
  obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hx
  exact ⟨_,hi,fun _ hy e => m _ (j.mem.mpr hy) (j.edge.mpr e)⟩

theorem foldUp (h : Fold N d r f) : Fold M (j.up d) (j.up r) (j.up f) := by
  refine ⟨j.graphUp h.1,?_⟩
  intro x hx y
  obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hx
  rw [j.evaluate h.1 hi]
  constructor
  · intro hy
    obtain ⟨k,hk,rfl⟩ := (j.members _ _).mp hy
    obtain ⟨l,hl,p,q⟩ := (h.2 i hi _).mp hk
    exact ⟨_,j.mem.mpr hl,j.edge.mpr p,j.edge.mpr q⟩
  rintro ⟨v,hv,p,q⟩
  obtain ⟨l,hl,rfl⟩ := (j.members _ _).mp hv
  rw [(val (j.graphUp h.1) q).2,j.evaluate h.1 hl,j.mem]
  exact (h.2 i hi _).mpr ⟨_,hl,j.edge.mp p,h.1.2 l hl⟩

theorem foldDown {u : M.obj} (h : Fold M (j.up d) (j.up r) u) :
    ∃ f, Fold N d r f ∧ j.up f = u := by
  obtain ⟨_,hf⟩ := foldExists (wfDown j h.wf)
  exact ⟨_,hf,foldUnique h.wf (foldUp j hf) h⟩

theorem productUp (h : Product N a b c) : Product M (j.up a) (j.up b) (j.up c) := by
  intro t
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := (j.members _ _).mp ht
    obtain ⟨x,y,hx,hy,rfl⟩ := (h _).mp hu
    exact ⟨_,_,j.mem.mpr hx,j.mem.mpr hy,j.ordered⟩
  rintro ⟨x,y,hx,hy,rfl⟩
  obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hx
  obtain ⟨k,hk,rfl⟩ := (j.members _ _).mp hy
  rw [←j.ordered,j.mem]
  exact (h _).mpr ⟨_,_,hi,hk,rfl⟩

theorem squareDown (h : Square M (j.up r) (j.up d)) : Square N r d := by
  intro t ht
  obtain ⟨x,y,hx,hy,e⟩ := h _ (j.mem.mpr ht)
  obtain ⟨i,hi,rfl⟩ := (j.members _ _).mp hx
  obtain ⟨k,hk,rfl⟩ := (j.members _ _).mp hy
  rw [←j.ordered] at e
  exact ⟨_,_,hi,hk,j.injective e⟩

theorem presentationDown (full : j.Full N.omega) {D R F : M.obj} (h : Presentation M D R F) :
    ∃ d r f, Presentation N d r f ∧ j.up d = D ∧ j.up r = R ∧ j.up f = F := by
  obtain ⟨sub,sq,hf,inj⟩ := h
  rw [←j.omega] at sub
  obtain ⟨d,rfl⟩ := full _ sub
  obtain ⟨t,ht⟩ := productExists N.omega N.omega
  have le : N.AtMost t N.omega := countableSquare (subsetInj (subRefl _)) (fun _ k => (ht _).mp k)
  have rs : M.sub R (j.up t) := by
    intro p hp
    obtain ⟨i,k,hi,hk,e⟩ := sq _ hp
    exact (productUp j ht _).mpr ⟨_,_,sub _ hi,sub _ hk,e⟩
  obtain ⟨r,rfl⟩ := j.fullOfInjection full le _ rs
  obtain ⟨f,hf',rfl⟩ := foldDown j hf
  refine ⟨_,_,_,⟨j.sub.mp sub,squareDown j sq,hf',?_⟩,rfl,rfl,rfl⟩
  intro x y hx hy e
  apply j.injective
  apply inj _ _ (j.mem.mpr hx) (j.mem.mpr hy)
  rw [j.evaluate hf'.1 hx,j.evaluate hf'.1 hy,e]

theorem hcDown (full : j.Full N.omega) {u : M.obj} (h : HC M u) :
    ∃ x, HC N x ∧ j.up x = u := by
  obtain ⟨v,hv,small⟩ := h
  obtain ⟨D,R,F,k,_,onto⟩ := present hv.2.1 small
  obtain ⟨i,hi,rfl⟩ := onto _ hv.1
  obtain ⟨d,r,f,hf,rfl,rfl,rfl⟩ := presentationDown j full k
  obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp hi
  exact ⟨_,hf.hc hx,(j.evaluate hf.2.2.1.1 hx).symm⟩

theorem hcUp (full : j.Full N.omega) (h : HC N x) : HC M (j.up x) := by
  obtain ⟨t,ht,le⟩ := h
  exact ⟨_,j.tcUp (j.fullOfInjection full le) ht,j.omega ▸ j.atMostUp le⟩

theorem allHCUp (full : j.Full N.omega) (h : AllHC N b) : AllHC M (j.up b) := by
  intro u
  rw [j.members]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hcUp j full ((h _).mp hx)
  intro hu
  obtain ⟨x,hx,rfl⟩ := hcDown j full hu
  exact ⟨x,(h _).mpr hx,rfl⟩

theorem imageFull (h : RealImage N c b) (full : j.Full c) : j.Full b := by
  obtain ⟨_,_,le,hf,onto⟩ := h
  exact j.fullOfSurjection (j.fullOfInjection full le) hf onto

theorem subHCDown (hc : Cantor N c) (hc' : Cantor M (j.up c)) (full : j.Full c)
    {S : M.obj} (h : SubHC M S) : ∃ s, SubHC N s ∧ j.up s = S := by
  obtain ⟨b,hb,p⟩ := allHCExists hc
  have h' := allHCUp j (j.fullOmega hc hc') hb
  have sub : M.sub S (j.up b) := fun x hx => (h' x).mpr (h x hx)
  obtain ⟨s,rfl⟩ := imageFull j p full _ sub
  exact ⟨s,fun x hx => (hb _).mp (j.sub.mp sub x hx),rfl⟩

end IU611.L
