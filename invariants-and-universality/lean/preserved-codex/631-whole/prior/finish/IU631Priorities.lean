import IU631Anchors
open IU823 IU631
open IU823FO (Model)
open IU631FO (Iso)
open ZFSet (pair)
open InvariantsUniversality.Chapter6
noncomputable section
namespace IU631Final
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
universe u v w
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
variable {α : Type v} {β : Type w} {A : Box Z α} {B : Box Z β}
variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ L} {n : ℕ}


abbrev Color (L : U) := Point L × ℕ
abbrev Values (Z : TransitiveZF L) := (XO Z).prod (N Z)
abbrev Three (L : U) := Fin 3 → QuotM L

theorem valInj (Z : TransitiveZF L) : Function.Injective (Values Z).c := by
  intro x y e
  obtain ⟨p,q⟩ := ZFSet.pair_injective e
  exact Prod.ext (xi Z _ p) (IU1082.nat_injective q)

def digit (Z : TransitiveZF L) (k : ℕ) : RealM L :=
  ⟨fun i => decide (i = k),by
    have eq : IU1082.real (fun i => decide (i = k)) = ({IU1082.nat k} : U) := by
      ext t
      simp [IU1082.real,eq_comm]
    rw [eq]
    exact Z.basic.singleton (Z.natural k)⟩

theorem digit_eq (Z : TransitiveZF L) (k : ℕ) :
    (C Z).c (digit Z k) = ({IU1082.nat k} : U) := by
  change IU1082.real (fun i => decide (i = k)) = _
  ext t
  simp [IU1082.real,eq_comm]

def signal (Z : TransitiveZF L) (a : Color L) :=
  (a.1.1,digit Z (Nat.pair (index a.1.2) a.2))

theorem signalInj (Z : TransitiveZF L) : Function.Injective (signal Z) := by
  intro a b e
  obtain ⟨q,r⟩ := Prod.mk.inj e
  have eq := congrArg (C Z).c r
  rw [digit_eq,digit_eq] at eq
  have m := IU1082.nat_injective (ZFSet.mem_singleton.mp
    (eq ▸ (show IU1082.nat (Nat.pair (index a.1.2) a.2) ∈
      ({IU1082.nat (Nat.pair (index a.1.2) a.2)} : U) by simp)))
  obtain ⟨t,p⟩ := Nat.pair_eq_pair.mp m
  exact Prod.ext (Prod.ext q (indexInj t)) p

theorem signalV (Z : TransitiveZF L) :
    V (Values Z) (fun a => ((Q Z).prod (C Z)).c (signal Z a)) := by
  let K₀ := K Z (omegaMem Z)
  have u := (V.fst (Q Z) K₀).up (N Z)
  have v : Num (Values Z) (fun a => index a.1.2) :=
    ((V.snd (Q Z) K₀).up (N Z)).congr fun _ => (term Z _).symm
  have k := v.pair (Num.last _)
  apply (u.pairing ((singletonV (N Z)).comp
    (B:=Values Z) (r:=fun a => Nat.pair (index a.1.2) a.2) k.v)).congr
  intro a
  exact congrArg _ (digit_eq Z _).symm

structure Palette (Z : TransitiveZF L) where
  paint : Three L → Color L
  internal : V (vec (Q Z) 3) (fun t => (Values Z).c (paint t))
  unordered : ∀ t v, bag (Q Z) t = bag (Q Z) v → paint t = paint v
  hits : ∀ S, Full (Q Z) S → ∀ y, ∃ t, Function.Injective t ∧
    (∀ i, t i ∈ S) ∧ paint t = y

theorem palette {J : U} (hj : Ternary Z J) : Nonempty (Palette Z) := by
  obtain ⟨a⟩ := qNonempty Z
  let R := fun (t : Three L) (y : Color L) =>
    edge J (bag (Q Z) t) (((Q Z).prod (C Z)).c (signal Z y))
  let T := vec (Q Z) 3
  have v : D (T.prod (Values Z)) (fun x => R x.1 x.2) :=
    edgeD hj.1.mem ((bagV (Q Z) 3).up _)
      ((signalV Z).comp (r:=Prod.snd) (V.snd T _))
  have u (x : Three L) (_ : True) (y z) (p : R x y) (q : R x z) : y = z := by
    obtain ⟨t,b,i,e⟩ := hj.1.exactDomain _ p
    have eq := (ZFSet.pair_injective e).1
    apply signalInj Z
    exact hj.1.single i (by rw [edge,eq]; exact p) (by rw [edge,eq]; exact q)
  obtain ⟨g,hg,eg⟩ := totalize (R:=R) (fixed T True) (bagV (Q Z) 3)
    (valInj Z) ((a,numTag 0),0) v
    (fun _ _ _ _ e _ => by unfold R; rw [e]) u
  choose f hf using fun x => (hg.total x trivial).exists
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · apply V.of_def (r:=f) (Values Z)
    apply (edgeD hg.mem ((bagV (Q Z) 3).up _) (V.snd T (Values Z))).congr
    rintro ⟨t,y⟩
    dsimp only
    apply Iff.trans _ (valInj Z).eq_iff.symm
    exact ⟨fun k => hg.single trivial k (hf t),by rintro rfl; exact hf _⟩
  · intro t z e
    exact hg.single (x:=t) trivial (hf t) (by rw [edge,e]; exact hf z)
  · intro S hs y
    obtain ⟨t,it,st,k⟩ := hj.2 S hs (signal Z y)
    exact ⟨t,it,st,hg.single trivial (hf t) (eg t trivial y k)⟩

end IU631Final
