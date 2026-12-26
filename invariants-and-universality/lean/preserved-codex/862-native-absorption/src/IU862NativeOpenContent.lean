import IU862NativeClopenSection

/-! The canonical open content, constructed by an increasing internal
bank of clopen sets; exact open-set values for any continuous extension. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4600000
set_option maxRecDepth 6000

def InsideCylinder (M : Model.{u}) (E : M.obj) (n : N M) (x : Real M) :=
  ∀ y : Real M, TapePrefix M n x y → M.mem y.v E

def OpenTile (M : Model.{u}) (E : M.obj) (n : N M) :=
  collect M fun x => M.mem x (C M) ∧ InsideCylinder M E n (view M x)

variable {Γ : Type u} {A : Ctx M Γ}

theorem dInsideCylinder {E : Γ → M.obj} {n : Γ → N M} {x : Γ → Real M}
    (dE : V A E) (dn : Num A n) (dx : RV A x) :
    D A (fun t => InsideCylinder M (E t) (n t) (x t)) := by
  apply IU821FO.allR
  let y := RV.view (V.last A)
  exact (dTapePrefix dn.up dx.up y).imp (y.v.mem dE.up)

theorem openTile_spec (E x : M.obj) (n : N M) : M.mem x (OpenTile M E n) ↔
    M.mem x (C M) ∧ InsideCylinder M E n (view M x) :=
  collect_spec _ (sep _ (dInsideCylinder (V.const E) (Num.const n) (RV.view (V.root M)))) _

theorem vOpenTile {E : Γ → M.obj} {n : Γ → N M} (dE : V A E) (dn : Num A n) :
    V A (fun t => OpenTile M (E t) (n t)) := by
  apply V.spec (r:=fun t H => ∀ x, M.mem x H ↔ M.mem x (C M) ∧
    InsideCylinder M (E t) (n t) (view M x))
  · apply D.all
    let x := V.last A.up
    exact (x.mem (V.last A).up).iff ((x.mem (V.const _)).and
      (dInsideCylinder dE.up.up dn.up.up (RV.view x)))
  · exact fun t H => ⟨fun h => M.ext _ _ fun x => (h x).trans (openTile_spec _ x _).symm,
      by rintro rfl; exact fun x => openTile_spec _ x _⟩

theorem openTile_clopen (E : M.obj) (n : N M) : InternallyClopen M (OpenTile M E n) := by
  refine ⟨fun _ h => ((openTile_spec _ _ _).mp h).1,n,?_⟩
  intro x y c
  have a : M.mem x.v (C M) := (C_spec _).mpr ⟨x,rfl⟩
  have b : M.mem y.v (C M) := (C_spec _).mpr ⟨y,rfl⟩
  simp only [openTile_spec,and_iff_right a,and_iff_right b,view_eq]
  exact ⟨fun h z e => h z (fun k l => (c k l).trans (e k l)),
    fun h z e => h z (fun k l => (c k l).symm.trans (e k l))⟩

theorem openTile_increasing (E : M.obj) {m n : N M} (h : m ≤ n) :
    M.sub (OpenTile M E m) (OpenTile M E n) := by
  intro x e
  rw [openTile_spec] at e ⊢
  exact ⟨e.1,fun y a => e.2 y (tape_prefix_lower a h)⟩

theorem openTile_sub (E : M.obj) (n : N M) : M.sub (OpenTile M E n) E := by
  intro x e
  rw [openTile_spec] at e
  obtain ⟨r,rfl⟩ := (C_spec _).mp e.1
  exact e.2 r (by rw [view_eq]; exact fun _ _ => rfl)

theorem openTile_union {E : M.obj} (s : M.sub E (C M))
    (o : TapeOpen M (fun x => M.mem x.v E)) (x : M.obj) :
    M.mem x E ↔ ∃ n : N M, M.mem x (OpenTile M E n) := by
  constructor
  · intro h
    have cx := s x h
    obtain ⟨r,rfl⟩ := (C_spec _).mp cx
    obtain ⟨n,l⟩ := o r h
    exact ⟨n,(openTile_spec _ _ _).mpr ⟨cx,by rwa [view_eq]⟩⟩
  · rintro ⟨n,h⟩
    exact openTile_sub E n x h

def OpenTileBank (M : Model.{u}) (E : M.obj) :=
  InternalGraph M M.omega (fun k => OpenTile M E (asN M k))

theorem openTileBank_graph (E : M.obj) :
    GraphOn M M.omega (OpenTileBank M E) (fun k => OpenTile M E (asN M k)) :=
  internal_graph_spec (vOpenTile (V.const E) (Num.norm (V.root M)))

theorem openTileBank_read (E : M.obj) (k : N M) :
    read M (OpenTileBank M E) k.v = OpenTile M E k := by
  rw [at_read (openTileBank_graph E) k.ok,asN_v]

theorem openTileBank_clopen (E : M.obj) (k : N M) :
    InternallyClopen M (read M (OpenTileBank M E) k.v) := by
  rw [openTileBank_read]
  exact openTile_clopen _ _

def ValueUnion (M : Model.{u}) (G : M.obj) :=
  collect M fun y => ∃ k : N M, y = read M G k.v

theorem valueUnion_spec (G y : M.obj) : M.mem y (ValueUnion M G) ↔ ∃ k : N M, y = read M G k.v := by
  apply collect_spec
  obtain ⟨R,h⟩ := replace M.omega ((V.const G).rd (V.root M))
  refine ⟨R,fun z => (h z).trans ?_⟩
  exact ⟨fun ⟨k,hz,q⟩ => ⟨⟨k,hz⟩,q⟩,fun ⟨k,q⟩ => ⟨k.v,k.ok,q⟩⟩

def UnionValues (M : Model.{u}) (G : M.obj) := M.sUnion (ValueUnion M G)

theorem unionValues_spec (G a : M.obj) :
    M.mem a (UnionValues M G) ↔ ∃ k : N M, M.mem a (read M G k.v) := by
  rw [UnionValues,M.union_spec]
  constructor
  · rintro ⟨c,h,hc⟩
    obtain ⟨k,rfl⟩ := (valueUnion_spec _ _).mp h
    exact ⟨k,hc⟩
  · rintro ⟨k,h⟩
    exact ⟨_,(valueUnion_spec _ _).mpr ⟨k,rfl⟩,h⟩

def CutSup (M : Model.{u}) (Cuts G c : M.obj) :=
  M.mem c Cuts ∧ (∀ k : N M, M.sub (read M G k.v) c) ∧
  ∀ z, M.mem z Cuts → (∀ k : N M, M.sub (read M G k.v) z) → M.sub c z

theorem cutSup_unique {Cuts G a b : M.obj} (h : CutSup M Cuts G a) (f : CutSup M Cuts G b) :
    a = b :=
  M.ext _ _ fun x => ⟨h.2.2 _ f.1 f.2.1 x,f.2.2 _ h.1 h.2.1 x⟩

theorem cutSup_of_union {Cuts G : M.obj} (h : M.mem (UnionValues M G) Cuts) :
    CutSup M Cuts G (UnionValues M G) :=
  ⟨h,fun k _x m => (unionValues_spec _ _).mpr ⟨k,m⟩,
    fun _z _ b x m => let ⟨k,e⟩ := (unionValues_spec _ _).mp m; b k x e⟩

theorem cutSup_congr {Cuts G H x : M.obj} (eq : ∀ k : N M, read M G k.v = read M H k.v) :
    CutSup M Cuts G x ↔ CutSup M Cuts H x := by unfold CutSup; simp only [eq]

def Increasing (M : Model.{u}) (G : M.obj) :=
  ∀ i j : N M, i ≤ j → M.sub (read M G i.v) (read M G j.v)

def MeasureBelow (M : Model.{u}) (Borel Cuts μ : M.obj) :=
  ∀ G A, Maps M M.omega Borel G → M.mem A Borel → Increasing M G →
    (∀ x, M.mem x A ↔ ∃ i : N M, M.mem x (read M G i.v)) →
    CutSup M Cuts (Values M μ G) (read M μ A)

def CanonicalOpenMass (M : Model.{u}) (v E : M.obj) :=
  UnionValues M (Values M v (OpenTileBank M E))

/-- Every genuine same-model continuous Borel extension gives the
least upper bound of the canonical internal clopen values. -/
theorem open_mass_is_cut_sup {Borel Cuts μ v E : M.obj} (sub : M.sub E (C M))
    (o : TapeOpen M (fun x => M.mem x.v E)) (hE : M.mem E Borel)
    (cb : M.sub (ClopenSpace M) Borel)
    (below : MeasureBelow M Borel Cuts μ) (ext : ExtendsClopen M μ v) :
    CutSup M Cuts (Values M v (OpenTileBank M E)) (read M μ E) := by
  have m : Maps M M.omega Borel (OpenTileBank M E) := by
    apply maps_on_omega
    · intro z
      have q := openTileBank_graph E
      exact (q z).trans (exists_congr fun j => and_congr_right fun hj => by simp only [at_read q hj])
    · intro k; exact cb _ ((clopenSpace_spec _).mpr (openTileBank_clopen E k))
  have inc : Increasing M (OpenTileBank M E) := by
    intro i j le
    rw [openTileBank_read,openTileBank_read]
    exact openTile_increasing _ le
  have union : ∀ x, M.mem x E ↔ ∃ i : N M, M.mem x (read M (OpenTileBank M E) i.v) := by
    intro x
    simp only [openTileBank_read]
    exact openTile_union sub o x
  have sup := below _ _ m hE inc union
  have ev (k : N M) : read M (Values M μ (OpenTileBank M E)) k.v =
      read M (Values M v (OpenTileBank M E)) k.v := by
    rw [values_read,values_read,ext _ (openTileBank_clopen E k)]
  exact (cutSup_congr ev).mp sup

/-- With actual cut-carrier closure for this union, the extension
must agree with the physically constructed open content. -/
theorem open_mass_forced {Borel Cuts μ v E : M.obj} (sub : M.sub E (C M))
    (o : TapeOpen M (fun x => M.mem x.v E)) (hE : M.mem E Borel)
    (cb : M.sub (ClopenSpace M) Borel)
    (below : MeasureBelow M Borel Cuts μ) (ext : ExtendsClopen M μ v)
    (cut : M.mem (CanonicalOpenMass M v E) Cuts) :
    read M μ E = CanonicalOpenMass M v E :=
  cutSup_unique (open_mass_is_cut_sup sub o hE cb below ext) (cutSup_of_union cut)

end IU862.Native.Iteration.Raw
end
