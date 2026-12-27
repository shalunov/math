import IU13BLzRecursion

/-! Every requirement is met by both internal chains. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X b K A B F G U V : M.obj}

def Directed (M : ZFCModel.{u}) (F : M.obj) : Prop :=
  ∀ D E, M.mem D F → M.mem E F → ∃ S, M.mem S F ∧ M.sub S D ∧ M.sub S E

structure Side (M : ZFCModel.{u}) (X A K F : M.obj) : Prop where
  start : M.mem A F
  chain : Directed M F
  link : Linked M X F
  meet : Hits M K F

theorem apart_mono (h : Apart M b A B) (x : M.sub U A) (y : M.sub V B) : Apart M b U V := by
  obtain ⟨W,m,c,d⟩ := h
  exact ⟨W,m,fun _ q => c _ (x _ q),fun _ q => d _ (y _ q)⟩

theorem linked_chain (a : M.mem A F) (h : Directed M F)
    (sub : ∀ D, M.mem D F → M.sub D X)
    (ne : ∀ D, M.mem D F → ∃ x, M.mem x D) : Linked M X F := by
  refine ⟨⟨A,a⟩,sub,?_⟩
  intro D E m n
  obtain ⟨S,w,z,r⟩ := h D E m n
  obtain ⟨x,k⟩ := ne S w
  exact ⟨x,z _ k,r _ k⟩

theorem fusion (s : SigmaOn M X b) (a : M.sub A X) (d : M.sub B X)
    (k : ¬Apart M b A B) (v : Book M M.omega X K) :
    ∃ F G, Side M X A K F ∧ Side M X B K G ∧
      ∀ D E, M.mem D F → M.mem E G → ¬Apart M b D E := by
  obtain ⟨J,e,h,o,m,sur⟩ := enumerate_book v
  obtain ⟨I,u,r,w⟩ := make_run s a d k h m
  obtain ⟨P,p⟩ := M.cut (M.power X) (M.env u)
    (fun z => ∃ i V, PairAt M (z 1) i (z 0) V) (by apply D.some; apply D.some; apply def_pairAt)
  obtain ⟨Q,q⟩ := M.cut (M.power X) (M.env u)
    (fun z => ∃ i U, PairAt M (z 1) i U (z 0)) (by apply D.some; apply D.some; apply def_pairAt)
  have l (D) : M.mem D P ↔ ∃ i V, PairAt M u i D V :=
    ⟨fun y => ((p D).mp y).2,fun ⟨i,V,y⟩ => (p D).mpr
      ⟨(M.laws.power_spec _ _).mpr (pair_info r y).2.1,i,V,y⟩⟩
  have j (E) : M.mem E Q ↔ ∃ i U, PairAt M u i U E :=
    ⟨fun y => ((q E).mp y).2,fun ⟨i,U,y⟩ => (q E).mpr
      ⟨(M.laws.power_spec _ _).mpr (pair_info r y).2.2.1,i,U,y⟩⟩
  have pa := (l _).mpr ⟨_,_,w⟩
  have qb := (j _).mpr ⟨_,_,w⟩
  have left : Directed M P := by
    intro D E x y
    obtain ⟨_,_,z⟩ := (l D).mp x
    obtain ⟨_,_,t⟩ := (l E).mp y
    rcases compare r w z t with c|c
    · exact ⟨E,y,c.1,fun _ z' => z'⟩
    · exact ⟨D,x,fun _ z' => z',c.1⟩
  have right : Directed M Q := by
    intro D E x y
    obtain ⟨_,_,z⟩ := (j D).mp x
    obtain ⟨_,_,t⟩ := (j E).mp y
    rcases compare r w z t with c|c
    · exact ⟨E,y,c.2,fun _ z' => z'⟩
    · exact ⟨D,x,fun _ z' => z',c.2⟩
  have bad (D E) (x : M.mem D P) (y : M.mem E Q) : ¬ Apart M b D E := by
    obtain ⟨_,_,z⟩ := (l D).mp x
    obtain ⟨_,_,t⟩ := (j E).mp y
    intro sep
    rcases compare r w z t with c|c
    · exact (pair_info r t).2.2.2 (apart_mono sep c.1 (fun _ m' => m'))
    · exact (pair_info r z).2.2.2 (apart_mono sep (fun _ m' => m') c.2)
  have hit (c) (hc : M.mem c K) :
      (∃ D U, M.mem D P ∧ M.mem U c ∧ M.sub D U) ∧
      (∃ E V, M.mem E Q ∧ M.mem V c ∧ M.sub E V) := by
    obtain ⟨i,hi,g⟩ := sur c (o _ hc)
    obtain ⟨U,V,t⟩ := total_pairs r w _ hi
    obtain ⟨D,E,n,H,_,_,f,⟨S,l',u'⟩,T,j',v'⟩ := pair_step r t
    have eq := (map_at m f).symm.trans g
    subst n
    exact ⟨⟨D,S,(l _).mpr ⟨_,_,H⟩,l',u'⟩,⟨E,T,(j _).mpr ⟨_,_,H⟩,j',v'⟩⟩
  exact ⟨P,Q,⟨pa,left,linked_chain pa left
    (fun _ x => (M.laws.power_spec _ _).mp ((p _).mp x).1)
    (fun _ x => no_empty s (bad _ _ x qb)),fun c hc => (hit c hc).1⟩,
    ⟨qb,right,linked_chain qb right
    (fun _ y => (M.laws.power_spec _ _).mp ((q _).mp y).1)
    (fun _ y => no_empty s (fun sep => bad _ _ pa y (apart_swap s a sep))),
      fun c hc => (hit c hc).2⟩,bad⟩

end IU13B.ModelBT.Line.Lz
