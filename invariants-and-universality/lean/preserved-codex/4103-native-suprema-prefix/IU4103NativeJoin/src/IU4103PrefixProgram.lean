import IU4103NativeOptimization
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ R j U u' v d e S T A B D J K P t b : V}

variable {X F : V}

def readCuts (X P θ j K : V) : Prop :=
  indexed K θ ∧ ∀ i r, val K i r ↔ i ∈ θ ∧ ∃ v, val j i v ∧ cutRow X P v r

def readCutsF (X P θ j K : Nat) : IU4102.F :=
  both (indexedF K θ) (.all (.all (iffF (valF (K+2) 1 0)
    (both (.mem 1 (θ+2)) (ex (both (valF (j+3) 2 0) (cutRowF (X+3) (P+3) 0 1)))))))

theorem readCutsS (s : Nat → V) (X P θ j K : Nat) :
    sat (readCutsF X P θ j K) s ↔ readCuts (s X) (s P) (s θ) (s j) (s K) := by
  simp only [readCutsF,readCuts,andS,indexedS,iffS,sat,valS,exS,cutRowS,push]

theorem readCutsEq (H : ZF V) (p : readCuts X P θ j A) (q : readCuts X P θ j B) :
    A = B := graphEq H p.1 q.1 fun i r => (p.2 i r).trans (q.2 i r).symm

theorem allAdmissible (H : ZF V) (oa : ord a) (hw : omega w) (Q θ R : V) :
    internal (adm Q a θ R) := by
  obtain ⟨z,_,empty⟩ := hw.1.1
  obtain ⟨M,e⟩ := competingSet H Q a θ R z a
  refine ⟨M,fun j => (e j).trans ⟨And.left,?_⟩⟩
  intro hj
  refine ⟨hj,fun _ _ _ v => subOfLe oa (typed hj.1 v).2,?_⟩
  rintro _ _ ⟨p,pz,_⟩
  exact (empty p pz).elim

/-- The graph F exists in the model even before the geometric properties
of P are supplied. It evaluates every admissible vector, and its literal
coordinate rows are sets of ordered pairs on the top row X. -/
structure PrefixProgram (Q a θ R X P F : V) : Prop where
  topRow : ∀ x, x ∈ X ↔ row Q a x
  defined : graph F (adm Q a θ R) (fun K => fam K (el θ))
  reads : ∀ j K, val F j K ↔ adm Q a θ R j ∧ readCuts X P θ j K
  coordinate : ∀ j K, val F j K → ∀ i v x y, val j i v →
    (rel K i x y ↔ x ∈ X ∧ y ∈ X ∧ meet P v x y)

theorem prefixProgramExists (H : ZF V) (hw : omega w) (oa : ord a)
    (tw : tower w a L C E Q) (θ R P : V) :
    ∃ X F, PrefixProgram Q a θ R X P F := by
  obtain ⟨X,top⟩ := IU4101.rowSet tw.2.2.1 (show le a a from .inr rfl)
  have src (j : V) (h : adm Q a θ R j) :
      ∃ K, readCuts X P θ j K ∧ ∀ i v x y, val j i v →
        (rel K i x y ↔ x ∈ X ∧ y ∈ X ∧ meet P v x y) := by
    obtain ⟨K,g,m,n⟩ := prefixFamily (D:=X) (P:=P) H h.1
    exact ⟨K,⟨g,m⟩,n⟩
  obtain ⟨F,g,f⟩ := makeGraph (B:=fun K => fam K (el θ)) H (allAdmissible H oa hw Q θ R)
    (readCuts X P θ) (ex (both (pairF 1 2 0) (readCutsF 3 4 5 2 0)))
    (push X (push P (fun _ => θ))) (by intros; simp only [exS,andS,pairS,readCutsS,push])
    (fun _ _ _ m => m.1) (by
      intro j h
      obtain ⟨K,p,_⟩ := src j h
      exact ⟨K,fun _ => ⟨fun q => readCutsEq H q p,fun e => e.symm ▸ p⟩⟩)
  refine ⟨X,F,top,g,f,?_⟩
  intro j K v
  obtain ⟨h,k⟩ := (f j K).mp v
  obtain ⟨K',p,n⟩ := src j h
  exact readCutsEq H p k ▸ n

theorem PrefixProgram.intersection (p : PrefixProgram Q a θ R X P F)
    (r : val F j K) (u : sub U θ) (s : sup j U u') {x y : V}
    (hx : row Q a x) (hy : row Q a y) :
    meet K U x y ↔ meet P u' x y :=
  joint (typed p.defined r).1.1 (p.coordinate j K r) u s
    ((p.topRow x).mpr hx) ((p.topRow y).mpr hy)

theorem PrefixProgram.observationClasses (p : PrefixProgram Q a θ R X P F)
    (r : val F j K) (tables : SupremumTables a θ j J D) (v : val J U u') :
    cls (row Q a) (meet K U) A ↔ cls (row Q a) (meet P u') A :=
  clsCongr (fun _ _ => p.intersection r (typed tables.cuts v).1 ((tables.cutValue _ _).mp v).2)

end IU4103
