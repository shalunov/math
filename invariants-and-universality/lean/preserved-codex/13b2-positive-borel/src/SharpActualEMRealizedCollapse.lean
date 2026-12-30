import SharpActualEMMostowski
import SharpActualEMSelectorHull
import SharpActualMarkedBase
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {H U T F A S E D I R W O Z γ : V.obj}

/-- Every transitive subset of the hull is fixed pointwise. The bad set
is separated from that subset, with no assumption on external ranks. -/
theorem sharp_actual_em_fixed_segment {B : V.obj} (bt : V.isTrans B) (bh : V.sub B H)
    (tr : V.isTrans T) (fm : V.Map F H T) (fo : V.Onto F H T)
    (atomic : ∀ x y, V.mem x H → V.mem y H →
      (V.mem (V.app F x) (V.app F y) ↔ V.mem x y)) :
    ∀ x, V.mem x B → V.app F x = x := by
  obtain ⟨N,r⟩ := V.cut B (V.env F) (fun s => ¬ V.atPair (s 1) (s 0) (s 0)) (by int16410)
  change ∀ x, V.mem x N ↔ V.mem x B ∧ ¬ V.atPair F x x at r
  intro x xb
  apply Classical.byContradiction
  intro no
  obtain ⟨y,yn,min⟩ := V.laws.foundation N
    (nonempty_set ((r x).mpr ⟨xb,fun e => no (map_at fm e)⟩))
  obtain ⟨yb,ne⟩ := (r y).mp yn
  have yh := bh y yb
  have fixed (z : V.obj) (zy : V.mem z y) : V.app F z = z := by
    apply map_at fm
    apply Classical.byContradiction
    exact fun nz => min _ zy ((r _).mpr ⟨bt _ yb _ zy,nz⟩)
  have eq : V.app F y = y := by
    apply V.laws.ext
    intro z
    constructor
    · intro h
      obtain ⟨u,uh,rfl⟩ := fo z (tr _ (fm.2 y yh).1 _ h)
      have uy := (atomic _ _ uh yh).mp h
      rw [fixed _ uy]
      exact uy
    · intro zy
      have h := (atomic _ _ (bh _ (bt _ yb _ zy)) yh).mpr zy
      rwa [fixed _ zy] at h
  have edge := (fm.2 y yh).2
  rw [eq] at edge
  exact ne edge

/-- An assignment into H has a unique image assignment over the collapse. -/
theorem sharp_actual_em_assignment_image {g : V.obj} (fm : V.Map F H T) (gm : V.Map g V.omega H) :
    ∃ t, V.Map t V.omega T ∧ sharpEMRelated V F g t ∧
      ∀ u, V.Map u V.omega T → sharpEMRelated V F g u → u = t := by
  obtain ⟨t,q⟩ := V.relate V.omega T (push g (V.env F))
    (fun s => ∃ x, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) x (s 1)) (by int16410)
  change V.Rel V.omega T t (fun i y => ∃ x, V.atPair g i x ∧ V.atPair F x y) at q
  obtain ⟨tm,_⟩ := q.map (fun i iw => by
    have a := gm.2 i iw
    have b := fm.2 _ a.1
    exact ⟨_,b.1,⟨_,a.2,b.2⟩,fun z _ ⟨x,ix,fx⟩ =>
      (map_at fm fx).symm.trans (congrArg (V.app F) (map_at gm ix).symm)⟩)
  have related : sharpEMRelated V F g t := by
    intro i x y ix iy
    obtain ⟨z,iz,zy⟩ := (q.2 i y (pair_domain gm ix).1 (pair_domain tm iy).2).mp iy
    exact ((map_at gm iz).symm.trans (map_at gm ix)) ▸ zy
  refine ⟨t,tm,related,?_⟩
  intro u um rel
  have eq (i : V.obj) (iw : V.mem i V.omega) : V.app u i = V.app t i :=
    (map_at fm (rel _ _ _ (gm.2 _ iw).2 (um.2 _ iw).2)).symm.trans
      (map_at fm (related _ _ _ (gm.2 _ iw).2 (tm.2 _ iw).2))
  apply V.laws.ext
  intro p
  constructor
  · intro pu
    obtain ⟨i,iw,rfl⟩ := um.1 _ pu
    rw [eq _ iw]
    exact (tm.2 _ iw).2
  · intro pt
    obtain ⟨i,iw,rfl⟩ := tm.1 _ pt
    rw [← eq _ iw]
    exact (um.2 _ iw).2

/-- Transport every internally coded assignment via one internal bijection,
including the surjectivity required for unrestricted target probes. -/
theorem sharp_actual_em_assignment_stock (fm : V.Map F H T) (fi : V.InjOn F H)
    (fo : V.Onto F H T) (env : ∀ t, V.mem t E ↔ V.Map t V.omega T) :
    ∃ Y J, (∀ g, V.mem g Y ↔ V.Map g V.omega H) ∧
      V.Map J Y E ∧ V.InjOn J Y ∧ V.Onto J Y E ∧
        ∀ g, V.mem g Y → sharpEMRelated V F g (V.app J g) := by
  obtain ⟨Y,ys⟩ := V.map_space V.omega H
  obtain ⟨J,r⟩ := V.relate Y E (V.env F)
    (fun s => sharpEMRelated V (s 2) (s 0) (s 1)) (by unfold sharpEMRelated; int16410)
  change V.Rel Y E J (sharpEMRelated V F) at r
  obtain ⟨jm,jr⟩ := r.map (fun g gy => by
    obtain ⟨t,tm,gt,u⟩ := sharp_actual_em_assignment_image fm ((ys _).mp gy)
    exact ⟨t,(env _).mpr tm,gt,fun b be => u b ((env _).mp be)⟩)
  obtain ⟨K,km,_,_,rev⟩ := inverse fm fi fo
  have left (t g : V.obj) (te : V.mem t E) (gy : V.mem g Y)
      (gt : sharpEMRelated V F g t) : sharpEMRelated V K t g := by
    intro i x y ix iy
    have yh := (pair_domain ((ys _).mp gy) iy).2
    have eq := map_at fm (gt _ _ _ iy ix)
    have k := (km.2 x (pair_domain ((env _).mp te) ix).2).2
    rw [← eq,rev _ yh] at k
    rw [eq] at k
    exact k
  refine ⟨Y,J,ys,jm,?_,?_,jr⟩
  · intro a b ay by' eq
    have te := (jm.2 _ ay).1
    obtain ⟨_,_,_,uniq⟩ := sharp_actual_em_assignment_image km ((env _).mp te)
    exact (uniq a ((ys _).mp ay) (left _ _ te ay (jr _ ay))).trans
      (uniq b ((ys _).mp by' ) (left _ _ te by' (eq.symm ▸ jr _ by'))).symm
  · intro t te
    obtain ⟨g,gm,tg,_⟩ := sharp_actual_em_assignment_image km ((env _).mp te)
    have gy := (ys _).mpr gm
    refine ⟨g,gy,map_at jm ((r.2 _ _ gy te).mpr ?_)⟩
    intro i y x iy ix
    obtain ⟨z,zh,rfl⟩ := fo x (pair_domain ((env _).mp te) ix).2
    have eq := (map_at km (tg _ _ _ ix iy)).symm.trans (rev _ zh)
    subst y
    exact (fm.2 _ zh).2

/-- One concrete level, including its original selector, the actual collapse
and a single internal graph transporting the entire internal assignment space. -/
structure SharpEMRealized (G : SharpEMDecoder V)
    (U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J : V.obj) : Prop where
  old : SharpEMReads G U A E D I S R W
  hull : SharpEMLocalHull G U O Z D S R H P Plus
  trans : V.isTrans T
  map : V.Map F H T
  inj : V.InjOn F H
  onto : V.Onto F H T
  atomic : ∀ x y, V.mem x H → V.mem y H → (V.mem (V.app F x) (V.app F y) ↔ V.mem x y)
  fixed : ∀ i, V.mem i γ → V.app F i = i
  bound : V.app F γ = γ
  mark : V.app F A = A
  inside : V.mem γ T ∧ V.mem A T
  new : SharpEMReads G T A E' D' I' S' R' W'
  stock : ∀ g, V.mem g Y ↔ V.Map g V.omega H
  transport : V.Map J Y E'
  injEnv : V.InjOn J Y
  ontoEnv : V.Onto J Y E'
  slots : ∀ g, V.mem g Y → sharpEMRelated V F g (V.app J g)
  truth : ∀ c g, V.mem c G.C → V.mem g Y →
    (V.atPair S c g ↔ V.atPair S' c (V.app J g))
  pushed : ∀ c g x, V.mem c G.C → V.mem g Y → V.mem x H →
    (V.atPair R (V.ordered c g) x ↔ V.atPair R' (V.ordered c (V.app J g)) (V.app F x))

/-- Bounded same-mark realization. No ordinals beyond the named cut are
required in Z. The hull, extensionality, collapse, and both truth tables are
outputs. The supplied level order is explicit. -/
theorem sharp_actual_em_realized_collapse (G : SharpEMDecoder V)
    (tr : V.isTrans U) (wo : sharpEMMinima V U O)
    (og : V.Ordinal γ) (ag : V.sub A γ) (zu : V.sub Z U)
    (gz : V.sub γ Z) (bound : V.mem γ Z) (az : V.mem A Z) :
    ∃ E D I S R W H P Plus T F E' D' I' S' R' W' Y J,
      SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J := by
  obtain ⟨E,D,I,S,R,W,old⟩ := sharp_actual_em_literal_rows G U A
  obtain ⟨H,P,Plus,h⟩ := sharp_actual_em_local_hull old tr wo zu
  obtain ⟨T,F,fm,fo,fi,tt,atomic⟩ := sharp_actual_em_mostowski h.separate
  have gh : V.sub γ H := fun i ig => h.seed _ (gz i ig)
  have fixed := sharp_actual_em_fixed_segment og.1 gh tt fm fo atomic
  have fix (x : V.obj) (xh : V.mem x H) (xg : V.sub x γ) : V.app F x = x := by
    apply V.laws.ext
    intro y
    constructor
    · intro yx
      obtain ⟨z,zh,rfl⟩ := fo _ (tt _ (fm.2 _ xh).1 _ yx)
      have zx := (atomic _ _ zh xh).mp yx
      rwa [fixed _ (xg _ zx)]
    · intro yx
      have yg := xg _ yx
      have e := (atomic _ _ (gh _ yg) xh).mpr yx
      rwa [fixed _ yg] at e
  have ah := h.seed _ az
  have bh := h.seed _ bound
  have fa := fix A ah ag
  have fg := fix γ bh (fun _ a => a)
  have same (x : V.obj) (xh : V.mem x H) : V.mem (V.app F x) A ↔ V.mem x A := by
    have e := atomic x A xh ah
    rwa [fa] at e
  obtain ⟨E',D',I',S',R',W',new⟩ := sharp_actual_em_literal_rows G T A
  obtain ⟨Y,J,ys,jm,ji,jo,jr⟩ := sharp_actual_em_assignment_stock fm fi fo new.env
  have all := sharp_actual_em_all_code_collapse old new h.inside fm fi fo atomic same h.counter
  refine ⟨E,D,I,S,R,W,H,P,Plus,T,F,E',D',I',S',R',W',Y,J,old,h,tt,fm,fi,fo,
    atomic,fixed,fg,fa,⟨fg ▸ (fm.2 _ bh).1,fa ▸ (fm.2 _ ah).1⟩,new,ys,jm,ji,jo,jr,
    fun c g cc gy => all c g _ cc ((ys _).mp gy) ((new.env _).mp (jm.2 _ gy).1) (jr _ gy),?_⟩
  intro c g x cc gy xh
  have gm := (ys _).mp gy
  have gu := sharp_em_map_widen gm h.inside
  have tm := (new.env _).mp (jm.2 _ gy).1
  obtain ⟨b,bm,gb⟩ := sharp_assignment_push_exists xh gm
  obtain ⟨u,um,tu⟩ := sharp_assignment_push_exists (fm.2 _ xh).1 tm
  have bu := sharp_em_map_widen bm h.inside
  have eq := all c b u cc bm um (sharp_actual_em_related_push gm tm bm um (jr _ gy) (fm.2 _ xh).2 gb tu)
  rw [old.inst _ _ _ cc gu (h.inside _ xh),new.inst _ _ _ cc tm (fm.2 _ xh).1]
  constructor
  · rintro ⟨b',bm',gb',yes⟩
    exact ⟨u,um,tu,eq.mp (sharp_assignment_push_unique gu bm' bu gb' gb ▸ yes)⟩
  · rintro ⟨u',um',tu',yes⟩
    exact ⟨b,bu,gb,eq.mpr (sharp_assignment_push_unique tm um' um tu' tu ▸ yes)⟩

end IU13B2.Dyadic.InternalTree.Loom
