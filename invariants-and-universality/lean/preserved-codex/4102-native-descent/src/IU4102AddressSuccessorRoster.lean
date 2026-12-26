import IU4102AddressDatum
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def PaddedOutput (w C j S prev edge mark f : V) : Prop :=
  RankedRoster w C j f ∧
    ∀ n y, val f n y ↔ n ∈ w ∧ PaddedEntry w S prev edge mark n y

def paddedOutputF (w C j S prev edge mark f : Nat) : F :=
  both (rankedRosterF w C j f) (.all (.all (iffF (valF (f+2) 1 0)
    (both (.mem 1 (w+2)) (paddedEntryF (w+2) (S+2) (prev+2) (edge+2) (mark+2) 1 0)))))

theorem paddedOutputS (s : Nat → V) (w C j S prev edge mark f : Nat) :
    sat (paddedOutputF w C j S prev edge mark f) s ↔
      PaddedOutput (s w) (s C) (s j) (s S) (s prev) (s edge) (s mark) (s f) := by
  simp only [paddedOutputF,PaddedOutput,andS,rankedRosterS,sat,iffS,valS,paddedEntryS,push]

def AddressSlotOutput (w C j M P R D prev G K d k f : V) : Prop :=
  ∃ S m, val D k S ∧ SlotMarker M P R G K d k j m ∧ PaddedOutput w C j S prev G m f

def addressSlotOutputF (w C j M P R D prev G K d k f : Nat) : F :=
  ex (ex (both (valF (D+2) (k+2) 1)
    (both (slotMarkerF (M+2) (P+2) (R+2) (G+2) (K+2) (d+2) (k+2) (j+2) 0)
      (paddedOutputF (w+2) (C+2) (j+2) 1 (prev+2) (G+2) 0 (f+2)))))

theorem addressSlotOutputS (s : Nat → V) (w C j M P R D prev G K d k f : Nat) :
    sat (addressSlotOutputF w C j M P R D prev G K d k f) s ↔
      AddressSlotOutput (s w) (s C) (s j) (s M) (s P) (s R) (s D) (s prev)
        (s G) (s K) (s d) (s k) (s f) := by
  simp only [addressSlotOutputF,AddressSlotOutput,exS,andS,valS,slotMarkerS,paddedOutputS,push]

def AddressedRoster (w C i j M P R D prev G K d F' : V) : Prop :=
  RankedRoster w C i F' ∧
    ∀ k f, val F' k f ↔ k ∈ w ∧ AddressSlotOutput w C j M P R D prev G K d k f

def addressedRosterF (w C i j M P R D prev G K d F' : Nat) : F :=
  both (rankedRosterF w C i F') (.all (.all (iffF (valF (F'+2) 1 0)
    (both (.mem 1 (w+2))
      (addressSlotOutputF (w+2) (C+2) (j+2) (M+2) (P+2) (R+2) (D+2)
        (prev+2) (G+2) (K+2) (d+2) 1 0)))))

theorem addressedRosterS (s : Nat → V) (w C i j M P R D prev G K d F' : Nat) :
    sat (addressedRosterF w C i j M P R D prev G K d F') s ↔
      AddressedRoster (s w) (s C) (s i) (s j) (s M) (s P) (s R) (s D) (s prev)
        (s G) (s K) (s d) (s F') := by
  simp only [addressedRosterF,AddressedRoster,andS,rankedRosterS,sat,iffS,valS,
    addressSlotOutputS,push]

/-- Compose the globally fixed tags and lift table with the actual masks
and physical parent plan; no choosing code witnesses between vertices.
The resulting entire roster belongs to the same model at its actual rank. -/
theorem actualAddressedRoster (H : ZF V) {w a L C E Q A M P R i j D prev G K d : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (A' : fam A (fun r => le r a)) (typeA : ∀ r z, val A r z → row C r z)
    (hM : fam M (LiftRecord C a))
    (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (ia : le i a) (sj : succ j i) (p : ParentPlan w j P) (hR : fam R (el i))
    (good : ∀ r f, val R r f → RankedRoster w C r f)
    (gd : graph D (el w) (fun S => sub S w)) (gg : RankedRoster w C j prev)
    (tag : BinaryRankTags C E j G K) (cd : row C j d) :
    ∃ F', ∀ F'', AddressedRoster w C i j M P R D prev G K d F'' ↔ F'' = F' := by
  have ji := (sj j).mpr (.inr rfl)
  obtain ⟨F',gF,eF⟩ := makeGraph (A := el w) (B := row C i)
    H ⟨w,fun _ => Iff.rfl⟩ (AddressSlotOutput w C j M P R D prev G K d)
    (ex (both (pairF 1 2 0) (addressSlotOutputF 3 4 5 6 7 8 9 10 11 12 13 2 0)))
    (push w (push C (push j (push M (push P (push R (push D
      (push prev (push G (push K fun _ => d))))))))))
    (by intros; simp only [exS,andS,pairS,addressSlotOutputS,push])
    (by
      rintro k f _ ⟨_,_,_,_,ef,_⟩
      exact (successorDiagramRow H t ia sj f).mpr ef)
    (by
      intro k kw
      obtain ⟨S,ks⟩ := total gd kw
      obtain ⟨m,cm,em⟩ := slotMarkerExists (k := k) H hw ha lad t A' typeA hM eM
        ia ji p hR good tag cd
      obtain ⟨f,hf,ef⟩ := paddedGraph (S := S) H hw gg tag.first cm
      refine ⟨f,fun g => ⟨?_,fun e => ⟨S,m,ks,(em m).mpr rfl,e.symm ▸ ⟨hf,ef⟩⟩⟩⟩
      rintro ⟨S',m',ks',em',h',e'⟩
      have ss := unique gd ks' ks
      subst S'
      have mm := (em m').mp em'
      subst m'
      exact graphValUnique H h' hf fun n u => (e' n u).trans (ef n u).symm)
  exact ⟨F',fun F'' => ⟨fun ⟨h,e⟩ => graphValUnique H h gF
    (fun k y => (e k y).trans (eF k y).symm),fun e => e.symm ▸ ⟨gF,eF⟩⟩⟩

end IU4102.Native
