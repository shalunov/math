import IU631Selection
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

variable {κ B W T G : M.obj} {p : N M} {z₀ : Real M}
def Packs (T : M.obj) (r : Real M) :=
  ∀ j w : N M, M.mem (cp j w).v r.v ↔ ∀ x, Extends w x → Test T j x

def Covers (M : Model.{u}) (κ B W : M.obj) (z : Real M) (p : N M) (r : Real M) :=
  ∃ T, Schedule p T ∧ Packs T r ∧ ∀ x, Common M κ B W p z x → ¬ Pass T x

def OpenAt (M : Model.{u}) (G : M.obj) (p j : N M) (x : Real M) :=
  ∃ n, M.mem (cp j (tab n (bit x))).v (read M G p.v)

def Joint (M : Model.{u}) (κ B W : M.obj) (z : Real M) (G : M.obj) :=
  ∀ p, ∃ T, Schedule p T ∧ (∀ j x, OpenAt M G p j x ↔ Test T j x) ∧
    ∀ x, Common M κ B W p z x → ¬ Pass T x

theorem packsD (ha : V A a) (hx : RV A x) : D A (fun t => Packs (a t) (x t)) := by
  unfold Packs
  repeat' first | with_reducible apply extendsD | word1
  exact hx.up.up

theorem packExists (T : M.obj) : ∃ r : Real M, Packs T r := by
  obtain ⟨s,e⟩ := sep M.omega (p:=fun v => ∀ x, Extends (hi (asN M v)) x →
    Test T (lo (asN M v)) x) (by repeat' first | with_reducible apply extendsD | word1)
  refine ⟨⟨s,fun _ h => ((e _).mp h).1⟩,fun j w => ?_⟩
  change M.mem _ s ↔ _
  rw [e,asN_v,lo_cp,hi_cp,and_iff_right (cp j w).ok]

theorem openAtD (ha : V A a) (hi : Num A i) (hj : Num A j) (hx : RV A x) :
    D A (fun t => OpenAt M (a t) (i t) (j t) (x t)) := by
  unfold OpenAt
  apply D.exN
  exact (hj.up.cp ((Num.norm (V.last _)).tab hx.bit.up)).v.mem
    (ha.up.rd hi.v.up)

theorem decodeCover {r : Real M} (s : Schedule p T) (u : Packs T r)
    (e : read M G p.v = r.v) (j : N M) (x : Real M) :
    OpenAt M G p j x ↔ Test T j x := by
  unfold OpenAt
  rw [e]
  constructor
  · rintro ⟨n,h⟩
    apply (u j _).mp h
    intro i hi
    rw [lo_tab] at hi
    rw [look_tab (bitIn x) hi,bit_bool]
  · intro h
    obtain ⟨n,h⟩ := s.1 j x h
    refine ⟨cp (topSlot p) n,(u _ _).mpr ?_⟩
    intro y hy
    apply h
    intro t ht k hk
    apply (bitIff _ _ _).mp
    have b := cpBound (usedBound ht) hk
    rw [hy _ (by rwa [lo_tab]),look_tab (bitIn x) b,bit_bool]

theorem chartRelation (M : Model.{u}) (κ B W : M.obj) (z : Real M) :
    ∃ R, ∀ p r, Related R p r ↔ Covers M κ B W z p r := by
  let P := fun t => ∃ (p : N M) (r : Real M),
    t = M.ordered p.v r.v ∧ Covers M κ B W z p r
  have d : D (base M) P := by
    unfold P Covers
    repeat' first | with_reducible apply scheduleD | with_reducible apply packsD | with_reducible apply commonD | with_reducible apply passD | word1
  obtain ⟨R,e⟩ := sep (bound M M.omega (M.power M.omega)) d
  refine ⟨R,fun p r => (e _).trans ?_⟩
  constructor
  · rintro ⟨_,k,x,h,t⟩
    obtain ⟨a,b⟩ := op_inj (M:=M) h
    rwa [N.ext a,Real.ext b]
  · exact fun t => ⟨insidePair p.ok ((M.power_spec _ _).mpr r.sub),p,r,rfl,t⟩

theorem selectGraph {f : N M → Real M} (hf : RV (base M) (fun t => f (asN M t))) :
    ∃ G, ∀ p : N M, read M G p.v = (f p).v := by
  obtain ⟨G,e⟩ := replace M.omega ((V.root M).ord hf.v)
  refine ⟨G,fun p => ?_⟩
  apply pick_spec
  · exact (e _).mpr ⟨_,p.ok,by rw [asN_v]⟩
  · intro v hv
    obtain ⟨u,_,h⟩ := (e _).mp hv
    obtain ⟨rfl,h⟩ := op_inj (M:=M) h
    rwa [asN_v] at h

theorem jointEscape (ad : AD M) (l : Linear M κ) (ord : OrderedLaw M κ) (B : M.obj)
    (hw : Functional M W) : ∃ (z : Real M) (G : M.obj), Joint M κ B W z G := by
  obtain ⟨z,h⟩ := omitted l ord B hw
  obtain ⟨R,e⟩ := chartRelation M κ B W z
  obtain ⟨f,df,hf⟩ := internalSelect ad R (by
    intro p
    obtain ⟨T,t,v⟩ := h p
    obtain ⟨r,u⟩ := packExists (M:=M) T
    exact ⟨r,(e _ _).mpr ⟨T,t,u,v⟩⟩)
  obtain ⟨G,g⟩ := selectGraph (f:=f) df
  refine ⟨z,G,fun p => ?_⟩
  obtain ⟨T,t,u,v⟩ := (e p _).mp (hf p)
  exact ⟨T,t,decodeCover t u (g p),v⟩
end IU631FO
