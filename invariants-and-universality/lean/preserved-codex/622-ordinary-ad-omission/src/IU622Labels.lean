import IU622JointLabels
open IU16410 IU823FO Classical IU622F
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622Join
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

open IU311Internal
variable {mode : IU622.Mode}

def ProductSet (M : Model.{u}) (κ C U : M.obj) :=
  ∀ z, M.mem z U ↔ ∃ i x, M.mem i κ ∧ M.mem x C ∧ z = M.ordered i x

theorem product_exists (M : Model.{u}) (κ C : M.obj) : ∃ U, ProductSet M κ C U := by
  obtain ⟨U,h⟩ := sep (IU622.box (native M) κ C)
    (p:=fun z => ∃ i x, M.mem i κ ∧ M.mem x C ∧ z = M.ordered i x) (by fo)
  refine ⟨U,?_⟩
  intro z
  rw [h]
  refine ⟨And.right,?_⟩
  rintro ⟨i,x,hi,hx,rfl⟩
  exact ⟨IU622.box_mem (zf M) hi hx,i,x,hi,hx,rfl⟩

def rowClass (L : IU622.Data (native M) mode) (i x : M.obj) :=
  IU311Internal.cut M L.C (fun y => M.atPair (read M L.E i) x y)

theorem vRowClass (L : IU622.Data (native M) mode) (hf : V A f) (hg : V A g) :
    V A (fun t => rowClass L (f t) (g t)) := by
  unfold rowClass Sets.atPair; obj311

theorem mem_rowClass (L : IU622.Data (native M) mode) (i x y : M.obj) :
    M.mem y (rowClass L i x) ↔ M.mem y L.C ∧ M.atPair (read M L.E i) x y :=
  mem_cut _ (p:=fun z => M.atPair (read M L.E i) x z) (by unfold Sets.atPair; fo) _

theorem row_exact (L : IU622.Data (native M) mode) {i x B : M.obj} (hi : M.mem i L.κ) :
    IU622.ClassOf (native M) L.E L.C i x B ↔ B = rowClass L i x := by
  constructor
  · rintro ⟨e,g,h⟩
    have eq : e = read M L.E i := (IU622.value (zf M) L.relations g).2
    subst e
    exact M.ext _ _ (fun y => (h y).trans (mem_rowClass L i x y).symm)
  · rintro rfl
    exact ⟨_,(L.relations.2 _ hi).2,mem_rowClass L i x⟩

def named (L : IU622.Data (native M) mode) (b i x : M.obj) :=
  M.ordered i (rowClass L i (read M b x))

theorem names_unique (L : IU622.Data (native M) mode) {P b : M.obj} (u : UniqueRows L P)
    (hb : IU622.Embeds (native M) b L.C) (im : IU622.Image (native M) b L.C P)
    {i j x y : M.obj} (hi : M.mem i L.κ) (hx : M.mem x L.C) (hy : M.mem y L.C)
    (e : named L b i x = named L b j y) : i = j ∧ x = y := by
  obtain ⟨rfl,q⟩ := op_inj e
  have l : M.mem (read M b y) (rowClass L i (read M b x)) := by
    rw [q]
    have k := (hb.1.2 _ hy).1
    exact (mem_rowClass L _ _ _).mpr ⟨k,(L.equivalences i hi).1 _ k⟩
  exact ⟨rfl,hb.2.1 _ _ hx hy (u i _ _ hi ((im _).mpr ⟨x,hx,rfl⟩)
    ((im _).mpr ⟨y,hy,rfl⟩) ((mem_rowClass L _ _ _).mp l).2)⟩

def listName (L : IU622.Data (native M) mode) (b d : M.obj) :=
  pick M.empty (fun z => ∃ i x, M.mem i L.κ ∧ M.mem x L.C ∧
    d = named L b i x ∧ z = M.ordered i x)

theorem listName_v (L : IU622.Data (native M) mode) (b : M.obj) :
    V (base M) (listName L b) := by
  unfold listName
  apply V.pick (r:=fun d z => ∃ i x, M.mem i L.κ ∧ M.mem x L.C ∧
    d = named L b i x ∧ z = M.ordered i x) (V.const _)
  unfold named rowClass Sets.atPair; obj311

theorem label_graph (L : IU622.Data (native M) mode) {P D' b U : M.obj} (u : UniqueRows L P)
    (hb : IU622.Embeds (native M) b L.C) (im : IU622.Image (native M) b L.C P)
    (r : IU622.Restriction (native M) L.E L.C L.κ P D') (pr : ProductSet M L.κ L.C U) :
    ∃ F, TagMap M F D' U ∧ ∀ i x, M.mem i L.κ → M.mem x L.C →
      M.atPair F (named L b i x) (M.ordered i x) := by
  have dom (d) : M.mem d D' ↔ ∃ i x, M.mem i L.κ ∧ M.mem x L.C ∧ d = named L b i x := by
    rw [r]
    constructor
    · rintro ⟨i,t,B,hi,ht,c,rfl⟩
      obtain ⟨x,hx,rfl⟩ := (im _).mp ht
      exact ⟨i,x,hi,hx,by rw [(row_exact L hi).mp c]; rfl⟩
    · rintro ⟨i,x,hi,hx,rfl⟩
      exact ⟨i,_,_,hi,(im _).mpr ⟨x,hx,rfl⟩,(row_exact L hi).mpr rfl,rfl⟩
  obtain ⟨F,on,e⟩ := map_exists D' (listName_v L b)
  have ev (i x) (hi : M.mem i L.κ) (hx : M.mem x L.C) :
      read M F (named L b i x) = M.ordered i x := by
    rw [e _ ((dom _).mpr ⟨i,x,hi,hx,rfl⟩)]
    unfold listName
    apply pick_spec
    · exact ⟨i,x,hi,hx,rfl,rfl⟩
    · rintro _ ⟨j,y,_,hy,h,rfl⟩
      obtain ⟨rfl,rfl⟩ := names_unique L u hb im hi hx hy h
      rfl
  refine ⟨F,⟨⟨fun t h => (on _).mp h,?_⟩,?_,?_,?_⟩,?_⟩
  · intro d hd
    refine ⟨?_,(on _).mpr ⟨d,hd,rfl⟩⟩
    obtain ⟨i,x,hi,hx,rfl⟩ := (dom d).mp hd
    exact (pr _).mpr ⟨i,x,hi,hx,ev i x hi hx⟩
  · intro a d ha hd q
    obtain ⟨i,x,hi,hx,rfl⟩ := (dom _).mp ha
    obtain ⟨j,y,hj,hy,rfl⟩ := (dom _).mp hd
    obtain ⟨rfl,rfl⟩ := op_inj ((ev i x hi hx).symm.trans (q.trans (ev j y hj hy)))
    rfl
  · intro z hz
    obtain ⟨i,x,hi,hx,rfl⟩ := (pr _).mp hz
    exact ⟨_,(dom _).mpr ⟨i,x,hi,hx,rfl⟩,ev i x hi hx⟩
  · intro i B hi
    obtain ⟨j,y,hj,hy,q⟩ := (dom _).mp hi
    obtain ⟨rfl,rfl⟩ := op_inj q
    exact ⟨y,ev _ _ hj hy⟩
  · intro i x hi hx
    exact (on _).mpr ⟨_,(dom _).mpr ⟨i,x,hi,hx,rfl⟩,
      congrArg (M.ordered _) (ev _ _ hi hx).symm⟩

end IU622Join
