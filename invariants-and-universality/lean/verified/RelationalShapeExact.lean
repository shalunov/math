module
public import UniformArrayCoreExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Packing
open IU.Root
noncomputable section

structure RelCode {I : Type u} (ar : I → ℕ) (a : Cardinal.{u}) where
  verts : Set (Slot a)
  truth : ∀ i, (Fin (ar i) → verts) → Bitslot.{u}

abbrev FullRel {I : Type u} (ar : I → ℕ) (a : Cardinal.{u}) :=
  ∀ i, (Fin (ar i) → Slot a) → Bitslot.{u}

def RelReceives {I : Type u} {ar : I → ℕ} {a b : Cardinal.{u}}
    (R : RelCode ar a) (S : RelCode ar b) : Prop :=
  ∃ f : R.verts ↪ S.verts, ∀ i x, S.truth i (fun j => f (x j)) = R.truth i x

def FullRelReceives {I : Type u} {ar : I → ℕ} {a b : Cardinal.{u}}
    (R : FullRel ar a) (S : FullRel ar b) : Prop :=
  ∃ f : Slot a ↪ Slot b, ∀ i x, S i (fun j => f (x j)) = R i x

def RelCover {I : Type u} (ar : I → ℕ) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (RelReceives (ar:=ar) (a:=a) (b:=b)) q

def FullRelCover {I : Type u} (ar : I → ℕ) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (FullRelReceives (ar:=ar) (a:=a) (b:=b)) q

def fullRelCode {I : Type u} {ar : I → ℕ} {a : Cardinal.{u}} (R : FullRel ar a) : RelCode ar a :=
  ⟨Set.univ,fun i x => R i (fun j => (x j).val)⟩

def padRel {I : Type u} {ar : I → ℕ} {a : Cardinal.{u}} (R : RelCode ar a) : FullRel ar a :=
  fun i x => if h : ∃ y : Fin (ar i) → R.verts, (fun j => (y j).val) = x then R.truth i h.choose else ⟨false⟩

theorem padRel_exact {I : Type u} {ar : I → ℕ} {a : Cardinal.{u}} (R : RelCode ar a)
    (i : I) (x : Fin (ar i) → R.verts) :
    padRel R i (fun j => (x j).val) = R.truth i x := by
  have h : ∃ y : Fin (ar i) → R.verts, (fun j => (y j).val) = fun j => (x j).val := ⟨x,rfl⟩
  have hx : h.choose = x := funext fun j => Subtype.ext (congrFun h.choose_spec j)
  unfold padRel
  rw [dite_eq_left h,hx]

theorem relCover_iff_full {I : Type u} (ar : I → ℕ) (a b q : Cardinal.{u}) :
    RelCover ar a b q ↔ FullRelCover ar a b q := by
  constructor
  · refine cofinalAt_of_coding fullRelCode padRel ?_ q
    rintro R S ⟨f,hf⟩
    let e : Slot a ↪ (fullRelCode R).verts := ⟨fun i => ⟨i,Set.mem_univ _⟩,fun _ _ h => congrArg Subtype.val h⟩
    refine ⟨e.trans (f.trans ⟨Subtype.val,Subtype.val_injective⟩),fun i x => ?_⟩
    change padRel S i (fun j => (f (e (x j))).val) = R i x
    exact (padRel_exact S i _).trans (hf i (fun j => e (x j)))
  · refine cofinalAt_of_coding padRel fullRelCode ?_ q
    rintro R S ⟨f,hf⟩
    refine ⟨⟨fun x => ⟨f x.val,Set.mem_univ _⟩,fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))⟩,
      fun i x => ?_⟩
    change S i (fun j => f (x j).val) = R.truth i x
    exact (hf i (fun j => (x j).val)).trans (padRel_exact R i x)

def RelNumber {I : Type u} (ar : I → ℕ) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | RelCover ar a b q}

#print axioms relCover_iff_full
end
end IU.Root.Packing
