module
public import JointGroupsFixedColorBaseExact

@[expose] public section
open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

def headAndIdentitySlot {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) : Slot b × Slot b ↪ Slot b :=
  toOrdinalSlots (slot_card_pair hb (Cardinal.mk_ord_toType b).le (Cardinal.mk_ord_toType b).le)

def readHostSlot {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (p : Slot b) : Slot b :=
  letI : Nonempty (Slot b × Slot b) := ⟨(zeroSlot hb,zeroSlot hb)⟩
  (Function.invFun (headAndIdentitySlot hb) p).1

theorem readHostSlot_encodes {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (p q : Slot b) :
    readHostSlot hb (headAndIdentitySlot hb (p,q)) = p := by
  let : Nonempty (Slot b × Slot b) := ⟨(zeroSlot hb,zeroSlot hb)⟩
  exact congrArg Prod.fst (Function.leftInverse_invFun (headAndIdentitySlot hb).injective (p,q))

section Paint
variable {r : ℕ} {b : Cardinal.{u}} {C : Type u} [AddCommGroup C]
variable (hb : ℵ₀ ≤ b) (H : Array r b C)

def clippedColor (g : Fin r → Slot b × ℕ) : C :=
  let c := H (fun i => readHostSlot hb (g i).1)
  if ∀ i, ((g i).2 : ℤ) • c = 0 then c else 0

theorem clippedColor_killed (g : Fin r → Slot b × ℕ) (i : Fin r) :
    ((g i).2 : ℤ) • clippedColor hb H g = 0 := by
  let c := H (fun j => readHostSlot hb (g j).1)
  change ((g i).2 : ℤ) • (if ∀ j, ((g j).2 : ℤ) • c = 0 then c else 0) = 0
  split_ifs with h
  · exact h i
  · exact smul_zero _

def paintedBankTensor : MultilinearMap ℤ (fun _ : Fin r => CyclicUniformBank b) C :=
  (finite_multicyclic_extend r (fun _ => Slot b × ℕ) (fun _ => Prod.snd)
    (clippedColor hb H) (clippedColor_killed hb H)).choose

theorem paintedBankTensor_gen (g : Fin r → Slot b × ℕ) :
    paintedBankTensor hb H (multicyclicGenerator (fun _ => Prod.snd) g) = clippedColor hb H g :=
  (finite_multicyclic_extend r (fun _ => Slot b × ℕ) (fun _ => Prod.snd)
    (clippedColor hb H) (clippedColor_killed hb H)).choose_spec g

def paintedFixedColor (R : SequenceQuotient C →+ C) : FixedColorHost r b C :=
  R.toIntLinearMap.compMultilinearMap (sequenceMultilinear (fun _ => paintedBankTensor hb H))

theorem paintedFixedColor_on (R : SequenceQuotient C →+ C) (x : Fin r → ℕ → CyclicUniformBank b)
    (c : C) (hR : ∀ z, R (sequenceDiagonal C z) = z)
    (h : ∃ N : ℕ, ∀ n ≥ N, paintedBankTensor hb H (fun i => x i n) = c) :
    paintedFixedColor hb H R (fun i => sequenceMk (x i)) = c := by
  change R (sequenceMultilinear (fun _ => paintedBankTensor hb H) (fun i => sequenceMk (x i))) = c
  rw [sequenceMultilinear_on]
  have he : sequenceMk (fun n => paintedBankTensor hb H (fun i => x i n)) = sequenceDiagonal C c :=
    (sequenceMk_eq_iff _ _).mpr h
  rw [he,hR]
end Paint

section GuestTags
variable {A : Type u} [AddCommGroup A] {S : AdditiveStages A} {a : Cardinal.{u}} (Q : StageCyclicPresentation A S a)

abbrev StageName := Σ n : ℕ, Q.I n

def stageNameSlot (ha : ℵ₀ ≤ a) : StageName Q ↪ Slot a :=
  let E : StageName Q ↪ Slot a × ℕ :=
    ⟨fun x => (toOrdinalSlots (Q.small x.1) x.2,x.1),fun x y h => by
      cases x with
      | mk n i =>
        cases y with
        | mk m j =>
          have hm : n = m := congrArg Prod.snd h
          subst m
          have hi : i = j := (toOrdinalSlots (Q.small n)).injective (congrArg Prod.fst h)
          subst j
          rfl⟩
  E.trans (toOrdinalSlots (by
    rw [Cardinal.mk_prod,Cardinal.mk_ord_toType,Cardinal.mk_nat,Cardinal.lift_uzero,Cardinal.lift_aleph0]
    exact (mul_le_mul' le_rfl ha).trans_eq (Cardinal.mul_eq_self ha)))

def stageNamePoint (ha : ℵ₀ ≤ a) (p : Slot a) : A :=
  if h : p ∈ Set.range (stageNameSlot Q ha) then
    ((Q.gen h.choose.1 h.choose.2) : A) else 0

theorem stageNamePoint_on (ha : ℵ₀ ≤ a) (n : ℕ) (j : Q.I n) :
    stageNamePoint Q ha (stageNameSlot Q ha ⟨n,j⟩) = (Q.gen n j).val := by
  let E := stageNameSlot Q ha
  have h : E ⟨n,j⟩ ∈ Set.range E := ⟨⟨n,j⟩,rfl⟩
  unfold stageNamePoint
  rw [dite_eq_left h]
  exact congrArg (fun v : StageName Q => (Q.gen v.1 v.2).val) (E.injective h.choose_spec)

def paintSlotAt {b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (label : Slot a → Slot b) (n : ℕ) : Q.I n ↪ Slot b × ℕ :=
  let E := toOrdinalSlots ((Cardinal.mk_ord_toType a).trans_le hab)
  ⟨fun j => (headAndIdentitySlot (ha.trans hab) (label (stageNameSlot Q ha ⟨n,j⟩),
        E (stageNameSlot Q ha ⟨n,j⟩)),Q.ord n j),
    fun j j' h => by
      have h1 := congrArg Prod.fst h
      have h2 := (headAndIdentitySlot (ha.trans hab)).injective h1
      have h3 := E.injective (congrArg Prod.snd h2)
      have h4 : (⟨n,j⟩ : StageName Q) = ⟨n,j'⟩ := (stageNameSlot Q ha).injective h3
      exact eq_of_heq (Sigma.mk.inj_iff.mp h4).2⟩

def paintEmbedAt {b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (label : Slot a → Slot b) (n : ℕ) :
    S.level n →+ CyclicUniformBank b :=
  (cyclicReindex (paintSlotAt Q ha hab label n) (n:=Q.ord n) (m:=Prod.snd) (fun _ => rfl)).comp
    (Q.iso n).symm.toAddMonoidHom

theorem paintEmbedAt_split {b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (label : Slot a → Slot b) (n : ℕ) :
    ∃ r : CyclicUniformBank b →+ S.level n, Function.LeftInverse r (paintEmbedAt Q ha hab label n) := by
  obtain ⟨r,hr⟩ := cyclicReindex_splits (paintSlotAt Q ha hab label n) (n:=Q.ord n) (m:=Prod.snd) (fun _ => rfl)
  refine ⟨(Q.iso n).toAddMonoidHom.comp r,fun x => ?_⟩
  change Q.iso n (r (cyclicReindex (paintSlotAt Q ha hab label n) (n:=Q.ord n) (m:=Prod.snd)
    (fun _ => rfl) ((Q.iso n).symm x))) = x
  rw [hr,(Q.iso n).apply_symm_apply]

theorem paintEmbedAt_on_gen {b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (label : Slot a → Slot b) (n : ℕ) (j : Q.I n) :
    paintEmbedAt Q ha hab label n (Q.gen n j) =
      DirectSum.of (fun i : Slot b × ℕ => IntCyclic i.2) (paintSlotAt Q ha hab label n j)
        (intCyclicOne ((paintSlotAt Q ha hab label n j).2)) := by
  change cyclicReindex (paintSlotAt Q ha hab label n) (n:=Q.ord n) (m:=Prod.snd) (fun _ => rfl)
      ((Q.iso n).symm (Q.iso n
        (DirectSum.of (fun i => IntCyclic (Q.ord n i)) j (intCyclicOne (Q.ord n j))))) = _
  rw [(Q.iso n).symm_apply_apply]
  exact cyclicReindex_one (paintSlotAt Q ha hab label n) (n:=Q.ord n) (m:=Prod.snd) (fun _ => rfl) j
end GuestTags

#print axioms paintEmbedAt_split
#print axioms paintedFixedColor_on
end
end IU.Root.Ch17.JointGroups
