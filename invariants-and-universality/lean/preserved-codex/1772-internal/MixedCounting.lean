import MixedEmbeds
/-! Two-way transport of covers and attainment. No lower bound is
inferred only from the nonexistence of small ground families. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}

variable {m : Mode r}

def RosterCover (m : Mode r) (J : Type u) (d : B) : Prop :=
  ∃ Y : J → N, (∀ j, m.checked true (Y j) d) ∧
    ∀ (c : B) (X : N), m.checked false X c → ∀ p : P, condition p ≤ d → condition p ≤ c →
      ∃ q ≤ p, ∃ j, ∃ E, m.checksMap (condition q) X (Y j) E

theorem names_iff : RosterCover m J d ↔ DenseMatrices m J d := by
  constructor
  · rintro ⟨Y,hh,h⟩
    choose H ok hr using fun i => Mode.normal (hh i)
    refine ⟨H,ok,?_⟩
    intro G a ha p pd pa
    obtain ⟨q,hq,j,E,e⟩ := h a _ (Mode.accepts.read ha) p pd pa
    exact ⟨q,hq,j,_,Mode.from_names (Mode.agrees.read G _)
      ((hr j).sub ((condition_mono hq).trans pd)) e⟩
  · rintro ⟨H,hh,h⟩
    refine ⟨fun j => (H j).readGraph L,fun j => Mode.accepts.read (hh j),?_⟩
    intro a X hx p pd pa
    obtain ⟨G,hg,eq⟩ := Mode.normal hx
    obtain ⟨q,hq,j,f,hf⟩ := h G a hg p pd pa
    exact ⟨q,hq,j,_,Mode.to_names (eq.sub ((condition_mono hq).trans pa))
      (Mode.agrees.read (H j) _) hf⟩

theorem can_label (J : Type u) :
    ∃ lab : J → PSet.{u}, ∀ i j, PSet.Equiv (lab i) (lab j) → i = j := by
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType (#J)).symm
  exact ⟨fun i => ordLabel _ (e i),fun i j h => e.injective (ordLabel_inj _ _ _ h)⟩

theorem family_iff : HasFamily m J d ↔ RosterCover m J d := by
  obtain ⟨lab,hl⟩ := can_label J
  exact ⟨fun h => names_iff.mpr (extract h),fun h => internalize lab hl (names_iff.mp h)⟩

theorem ordinary_iff (l : Levels r) :
    HasFamily (.ordinary l) J d ↔ NamedOrdCover l J d := by
  rw [family_iff]
  constructor
  · rintro ⟨Y,t,h⟩
    refine ⟨Y,t,?_⟩
    intro a X hx p pd pa
    obtain ⟨q,hq,j,E,e⟩ := h a X hx p pd pa
    exact ⟨q,hq,j,E,e.1⟩
  · rintro ⟨Y,t,h⟩
    refine ⟨Y,t,?_⟩
    intro a X hx p pd pa
    obtain ⟨q,hq,j,E,e⟩ := h a X hx p pd pa
    exact ⟨q,hq,j,E,e,fun z => False.elim z,fun z => False.elim z⟩

theorem valency_iff (l : Levels r) :
    HasFamily (.valency l) J d ↔ NamedValCover l J d := by
  rw [family_iff]
  constructor
  · rintro ⟨Y,t,h⟩
    refine ⟨Y,t,?_⟩
    intro a X hx p pd pa
    obtain ⟨q,hq,j,E,e⟩ := h a X hx p pd pa
    exact ⟨q,hq,j,E,e.2.1 trivial⟩
  · rintro ⟨Y,t,h⟩
    refine ⟨Y,t,?_⟩
    intro a X hx p pd pa
    obtain ⟨q,hq,j,E,e⟩ := h a X hx p pd pa
    exact ⟨q,hq,j,E,e.1,fun _ => e,fun z => False.elim z⟩

theorem bipartite_iff (l : Levels r) :
    HasFamily (.bipartite l) J d ↔ Bip.Cover l J d := by
  rw [family_iff]
  constructor
  · rintro ⟨Y,t,h⟩
    refine ⟨Y,t,?_⟩
    intro a X hx p pd pa
    obtain ⟨q,hq,j,E,e⟩ := h a X hx p pd pa
    exact ⟨q,hq,j,E,e.2.1 trivial⟩
  · rintro ⟨Y,t,h⟩
    refine ⟨Y,t,?_⟩
    intro a X hx p pd pa
    obtain ⟨q,hq,j,E,e⟩ := h a X hx p pd pa
    exact ⟨q,hq,j,E,e.1,fun _ => e,fun z => False.elim z⟩

theorem forest_iff (l : Levels r) :
    HasFamily (.forest l) J d ↔ Wood.Cover l J d := by
  rw [family_iff]
  constructor
  · rintro ⟨Y,t,h⟩
    refine ⟨Y,t,?_⟩
    intro a X hx p pd pa
    obtain ⟨q,hq,j,E,e⟩ := h a X hx p pd pa
    exact ⟨q,hq,j,E,e.2.2 trivial⟩
  · rintro ⟨Y,t,h⟩
    refine ⟨Y,t,?_⟩
    intro a X hx p pd pa
    obtain ⟨q,hq,j,E,e⟩ := h a X hx p pd pa
    exact ⟨q,hq,j,E,e.1.1,fun _ => e.1,fun _ => e⟩

theorem unrestricted_below (h : HasFamily (.unrestricted (r := r)) J d)
    (p : P) (hp : condition p ≤ d) : BelowBooleanCover L J p := by
  obtain ⟨H,_,hH⟩ := extract h
  apply (cover_iff_matrix (ordLabel_inj _)).mpr
  refine ⟨H,?_⟩
  intro X q hq
  obtain ⟨t,ht,j,f,hf⟩ := hH X ⊤ trivial q ((condition_mono hq).trans hp) le_top
  exact ⟨t,ht,j,f,hf.map⟩

theorem unrestricted_upper (h : FixedBooleanCover (P := P) L J) (d : B) :
    HasFamily (.unrestricted (r := r)) J d := by
  obtain ⟨lab,hl⟩ := can_label J
  apply internalize lab hl
  obtain ⟨H,hH⟩ := h
  refine ⟨H,fun _ => trivial,?_⟩
  intro X _ _ p _ _
  obtain ⟨q,hq,j,z,hz⟩ := hH X p
  exact ⟨q,hq,j,_,Mode.map_unrestricted (to_map (ordLabel_inj _) (z := z) hz.1 hz.2.1 hz.2.2)⟩

def spectrum (m : Mode r) (d : B) : Set Cardinal.{u} :=
  {k | ∃ J : Type u, #J = k ∧ HasFamily m J d}

def number (m : Mode r) (d : B) : Cardinal.{u} := sInf (spectrum m d)

/-- An attained least size. Every potential smaller index set is tested
through the given internal function, even if it was not checked. -/
def Exact (m : Mode r) (d : B) (t : Cardinal.{u}) : Prop :=
  number m d = t ∧
  (∃ (J : Type u) (F : Family r J d), #J = t ∧ (∀ j, d ≤ F.idx.live j) ∧ Receives m F) ∧
  ∀ (J : Type u) (U T : N), Satisfies m d U T J → t ≤ #J

theorem attain {S : Set Cardinal.{u}} {t : Cardinal.{u}} (ht : t ≠ 0)
    (eq : sInf S = t) : t ∈ S := by
  have hit : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,Cardinal.sInf_empty] at eq
    exact ht eq.symm
  exact eq ▸ csInf_mem hit

theorem exact_of_number {t : Cardinal.{u}} (ht : t ≠ 0) (eq : number m d = t) :
    Exact m d t := by
  obtain ⟨J,hJ,h⟩ := attain (S := spectrum m d) ht eq
  obtain ⟨H,hh,hall⟩ := extract h
  obtain ⟨lab,hl⟩ := can_label J
  let F := bundle (checkedList lab hl d) (fun j => full (H j)) (fun _ => le_top)
  refine ⟨eq,⟨J,F,hJ,fun _ => le_rfl,hh,?_⟩,?_⟩
  · intro X a hx p pd pa
    obtain ⟨q,hq,j,f,hf⟩ := hall X.mat a hx.2.1 p pd pa
    exact ⟨q,hq,j,(condition_mono hq).trans pd,
      Embeds.fullTarget (X := X) (Y := full (H j)) hf (fun _ => le_top)⟩
  · intro K U T hc
    exact eq.ge.trans (csInf_le' (s := spectrum m d) (a := #K) ⟨K,rfl,U,T,hc⟩)

theorem unrestricted_exact {t : Cardinal.{u}} (ht : t ≠ 0)
    (h : ExactHosts P r t) (hd : d ≠ ⊥) : Exact .unrestricted (r := r) d t := by
  apply exact_of_number ht
  let S := {k | ∃ J : Type u, #J = k ∧ FixedBooleanCover (P := P) L J}
  obtain ⟨J,hJ,hf⟩ := attain (S := S) ht h.1
  have hit : t ∈ spectrum (.unrestricted (r := r)) d := ⟨J,hJ,unrestricted_upper hf d⟩
  refine le_antisymm (csInf_le' hit) (le_csInf ⟨_,hit⟩ ?_)
  rintro _ ⟨K,rfl,hk⟩
  have hex : ∃ p : P, condition p ≤ d := by
    by_contra hn
    exact hd (bot_unique fun p z => (hn ⟨p,(condition_le_iff _ _).mpr z⟩).elim)
  obtain ⟨p,hp⟩ := hex
  let T := {k | ∃ A : Type u, #A = k ∧ BelowBooleanCover L A p}
  have memk : #K ∈ T := ⟨K,rfl,unrestricted_below hk p hp⟩
  exact (h.2 p).ge.trans (csInf_le' memk)

theorem numbers (l : Levels r) (d : B) :
    number (.ordinary l) d = namedOrdNumber l d ∧
    number (.valency l) d = namedValNumber l d ∧
    number (.bipartite l) d = Bip.number l d ∧
    number (.forest l) d = Wood.number l d := by
  unfold number spectrum namedOrdNumber namedValNumber Bip.number Wood.number
  simp only [ordinary_iff,valency_iff,bipartite_iff,forest_iff,and_self]

end MixedBV.Internal
end
