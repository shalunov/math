import IU631Base

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

abbrev C (Z : TransitiveZF M) := Box.real Z

theorem realInj (Z : TransitiveZF M) : Function.Injective (C Z).c :=
  fun _ _ h => Subtype.ext (IU1082.real_injective h)

def cls (x : RealM M) : U :=
  ZFSet.range (fun y : {y : RealM M // E0 x.val y.val} => IU1082.real y.val.val)

theorem inClass (x y : RealM M) :
    IU1082.real y.val ∈ cls x ↔ E0 x.val y.val := by
  rw [cls,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨z,h⟩,e⟩
    have k : z = y := Subtype.ext (IU1082.real_injective e)
    exact k ▸ h
  · exact fun h => ⟨⟨y,h⟩,rfl⟩

theorem cls_eq {x y : RealM M} : cls x = cls y ↔ E0 x.val y.val := by
  constructor
  · intro h
    apply (inClass x y).mp
    rw [h]
    exact (inClass y y).mpr ⟨0,fun _ _ => rfl⟩
  · rintro ⟨n,hn⟩
    ext u
    rw [cls,cls,ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨⟨z,m,hm⟩,rfl⟩
      exact ⟨⟨z,max n m,fun i hi => (hn i (le_trans (le_max_left _ _) hi)).symm.trans
        (hm i (le_trans (le_max_right _ _) hi))⟩,rfl⟩
    · rintro ⟨⟨z,m,hm⟩,rfl⟩
      exact ⟨⟨z,max n m,fun i hi => (hn i (le_trans (le_max_left _ _) hi)).trans
        (hm i (le_trans (le_max_right _ _) hi))⟩,rfl⟩

theorem clsV (Z : TransitiveZF M) : V (C Z) cls := by
  apply V.subset (C Z)
  · intro x u h
    obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp h
    exact ((C Z).spec _).mpr ⟨y.val,rfl⟩
  · let B := (C Z).prod (C Z)
    let G := B.prod (N Z)
    have i := Num.last G
    have x := ((V.fst (C Z) (C Z)).up (N Z)).up (N Z)
    have y := ((V.snd (C Z) (C Z)).up (N Z)).up (N Z)
    have e := (i.v.mem x).iff (i.v.mem y)
    have d := (((Num.last B).up (N Z)).le i).imp e
    apply (D.some (A:=B) (N Z) (D.each (A:=G) (N Z) d)).congr
    rintro ⟨x,y⟩
    change (∃ n, ∀ j, n ≤ j → (IU1082.nat j ∈ IU1082.real x.val ↔
      IU1082.nat j ∈ IU1082.real y.val)) ↔ IU1082.real y.val ∈ cls x
    simp only [inClass,IU1082.mem_real,E0,← Bool.eq_iff_iff]

abbrev QuotM (M : U) := Set.range (@cls M)
def q (x : RealM M) : QuotM M := ⟨cls x,x,rfl⟩
def Q (Z : TransitiveZF M) : Box Z (QuotM M) :=
  Box.make Z Subtype.val (by
    refine ⟨_,(clsV Z).image,fun t => ?_⟩
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨x,e⟩ => ⟨q x,e⟩,by rintro ⟨y,rfl⟩; exact y.property⟩)

theorem q_onto (M : U) : Function.Surjective (@q M) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

theorem q_eq (x y : RealM M) : q x = q y ↔ E0 x.val y.val :=
  Subtype.ext_iff.trans cls_eq

def codeBits (x : Fin n → RealM M) (p : Fin n → Fin n) (k : ℕ) : Bool :=
  decide (∃ i : Fin n, (k.unpair.1 = i.val + 1 ∧ (x i).val k.unpair.2 = true) ∨
    k = Nat.pair 0 (Nat.pair i.val (p i).val))

theorem codeV (Z : TransitiveZF M) (p : Fin n → Fin n) :
    V (vec (C Z) n) (fun x => IU1082.real (codeBits x p)) := by
  let G := vec (C Z) n
  apply V.real
  have k := Num.last G
  simp only [codeBits,decide_eq_true_eq]
  apply anyF
  intro i
  have e := k.right.v.mem ((entry (C Z) i).up (N Z))
  exact ((k.left.eq (Num.const (i.val+1))).and
    (e.congr fun _ => IU1082.mem_real _ _)).or (k.eq (Num.const _))

def code (Z : TransitiveZF M) (x : Fin n → RealM M) (p : Fin n → Fin n) :
    RealM M := ⟨codeBits x p,(codeV Z p).memM x⟩

theorem readRep (Z : TransitiveZF M) (x : Fin n → RealM M) (p : Fin n → Fin n)
    (i : Fin n) (j : ℕ) : (code Z x p).val (Nat.pair (i.val+1) j) = (x i).val j := by
  apply Bool.eq_iff_iff.mpr
  simp [code,codeBits,Nat.pair_eq_pair,Fin.val_inj]

theorem readPos (Z : TransitiveZF M) (x : Fin n → RealM M) (p : Fin n → Fin n)
    (i j : Fin n) : (code Z x p).val (Nat.pair 0 (Nat.pair i.val j.val)) = true ↔
      j = p i := by
  simp [code,codeBits,Nat.pair_eq_pair,Fin.val_inj]

theorem uniqueCode (Z : TransitiveZF M) {x y : Fin n → RealM M} {p r : Fin n → Fin n}
    (h : code Z x p = code Z y r) : x = y ∧ p = r := by
  constructor
  · funext i
    apply Subtype.ext
    funext j
    rw [← readRep Z x p,← readRep Z y r,h]
  · funext i
    exact (readPos Z y r i (p i)).mp (h ▸ (readPos Z x p i (p i)).mpr rfl)
end IU631
