import IU631Maps

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 220000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ M} {b : Tag κ → ℕ} {w : U}

theorem goodD (hb : Num (K Z h) b) {s : α → Fin n → Tag κ}
    (hs : ∀ i, V A (fun x => (K Z h).c (s x i))) (i : Fin 3 → Fin n) :
    D A (fun x => Good b (s x) i) := by
  apply (fixed A (Function.Injective i)).and
  apply everyF
  intro j
  exact (hb.comp (f:=fun x => s x (i j)) (hs _)).eq
    (hb.comp (f:=fun x => s x (i 0)) (hs _))

theorem hd (hb : Num (K Z h) b) {s : α → Fin n → Tag κ}
    (hs : ∀ i, V A (fun x => (K Z h).c (s x i))) : D A (fun x => H b (s x)) := by
  have e : D A (fun x => ∀ i j, i < j → s x i < s x j) := by
    apply everyF
    intro i
    apply everyF
    intro j
    exact (fixed A _).imp (((hs i).mem (hs j)).congr
      fun _ => Ordinal.toZFSet_mem_toZFSet_iff)
  exact (e.congr (q:=fun x => StrictMono (s x))
    fun _ => ⟨fun r _ _ => r _ _,fun r _ _ l => r l⟩).and
    (anyF (p:=fun x i => Good b (s x) i) (goodD hb hs))

theorem sortUnique {s t : Fin n → Tag κ} (e : bag (K Z h) s = bag (K Z h) t)
    (hs : StrictMono s) (ht : StrictMono t) : s = t := by
  apply (hs.range_inj_of_wellFoundedLT ht).mp
  ext a
  exact ⟨by rintro ⟨i,rfl⟩; obtain ⟨j,u⟩ := sameBag (ki Z h) e i; exact ⟨j,u.symm⟩,
    by rintro ⟨i,rfl⟩; obtain ⟨j,u⟩ := sameBag (ki Z h) e.symm i; exact ⟨j,u.symm⟩⟩

abbrev Input (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) (n : ℕ) :=
  (C Z).prod (vec (K Z h) n)

def unpack (s : Fin n → Tag κ) (x : Fin n → RealM M) (p : Fin n → Fin n) :=
  fun i => (q (x i),s (p i))

def Record (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) (w : U)
    (a : RealM M × (Fin n → Tag κ)) (y : Tag κ) : Prop :=
  ∃ (x : Fin n → RealM M) (p : Fin n → Fin n), code Z x p = a.1 ∧
    Function.Injective (unpack a.2 x p) ∧
    ∃ u, edge w (graph (X Z h) (unpack a.2 x p)) ((X Z h).c (u,y))

theorem recordD (n : ℕ) (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) (hw : w ∈ M) :
    D ((Input Z h n).prod (K Z h)) (fun a => Record Z h w a.1 a.2) := by
  let T := vec (K Z h) n
  let I := Input Z h n
  let E := I.prod (K Z h)
  let L := vec (C Z) n
  let G := E.prod L
  apply D.ex L
  apply anyF
  intro p
  have c := (codeV Z p).comp (r:=Prod.snd) (V.snd E L)
  have x := ((V.fst (C Z) T).up (K Z h)).up L
  have s := ((V.snd (C Z) T).up (K Z h)).up L
  have test : D G (fun a => code Z a.2 p = a.1.1.1) :=
    (c.eq x).congr fun a => by
      change (C Z).c (code Z a.2 p) = (C Z).c a.1.1.1 ↔ _
      exact (realInj Z).eq_iff
  apply test.and
  let r := fun a : ((RealM M × (Fin n → Tag κ)) × Tag κ) × (Fin n → RealM M) =>
    unpack a.1.1.2 a.2 p
  have v : V G (fun a => graph (X Z h) (r a)) := by
    apply pack
    intro i
    have u := (entry (C Z) i).comp (r:=Prod.snd) (V.snd E L)
    have t := project (A:=G) (B:=K Z h) (f:=fun a => a.1.1.2) s (p i)
    exact ((clsV Z).comp (B:=G) (r:=fun a => a.2 i) u).pairing t
  apply ((injD _ (xi Z h) n).comp (r:=r) v).and
  apply D.ex (Q Z)
  exact edgeD hw (v.up (Q Z)) ((V.snd G (Q Z)).pairing (((V.snd I (K Z h)).up L).up (Q Z)))

theorem readBack (hb : Num (K Z h) b) (d : Tag κ)
    (hw : Witness (X Z h) n (graph (X Z h)) w) :
    ∃ f, MapOn M (fun a : RealM M × (Fin n → Tag κ) => H b a.2)
      (TestCode Z h) (K Z h).c f ∧
    ∀ (s : Fin n → Tag κ), H b s → ∀ t : Fin n → QuotM M × Tag κ, Function.Injective t →
      (∀ i, ∃ j, (t i).2 = s j) → ∀ y, edge w (graph (X Z h) t) ((X Z h).c y) →
        ∃ x, edge f (TestCode Z h (x,s)) ((K Z h).c y.2) := by
  let T := vec (K Z h) n
  let I := Input Z h n
  have dom : D I (fun a => H b a.2) :=
    hd (A:=I) (n:=n) (s:=fun a => a.2) hb (fun i => (entry (K Z h) i).comp (r:=Prod.snd) (V.snd (C Z) T))
  have val : V I (TestCode Z h) :=
    (V.fst (C Z) T).pairing ((bagV (K Z h) n).comp (r:=Prod.snd) (V.snd (C Z) T))
  have ext (a z : RealM M × (Fin n → Tag κ)) (ha : H b a.2) (hz : H b z.2)
      (e : TestCode Z h a = TestCode Z h z) : a = z := by
    obtain ⟨u,v⟩ := ZFSet.pair_injective e
    exact Prod.ext (realInj Z u) (sortUnique (Z:=Z) (h:=h) v ha.1 hz.1)
  have uniq (a : RealM M × (Fin n → Tag κ)) (_ : H b a.2) (y z : Tag κ)
      (hy : Record Z h w a y) (hz : Record Z h w a z) : y = z := by
    obtain ⟨x,p,e,i,u,r⟩ := hy
    obtain ⟨x',p',e',_,u',r'⟩ := hz
    obtain ⟨rfl,rfl⟩ := uniqueCode Z (e.trans e'.symm)
    exact congrArg Prod.snd (hw.1.single i r r')
  obtain ⟨f,hf,hg⟩ := totalize (R:=Record Z h w) dom val (ki Z h) d
    (recordD n Z h hw.1.mem) (fun a z ha hz e _ => by rw [ext a z ha hz e]) uniq
  refine ⟨f,hf,?_⟩
  intro s hs t ht pos y hw'
  choose p hp using pos
  choose x hx using fun i => q_onto M (t i).1
  have eq : unpack s x p = t := funext fun i => Prod.ext (hx i) (hp i).symm
  refine ⟨code Z x p,hg (_,s) hs y.2 ⟨x,p,rfl,?_,y.1,?_⟩⟩
  · change Function.Injective (unpack s x p)
    rwa [eq]
  · change edge w (graph (X Z h) (unpack s x p)) ((X Z h).c y)
    rwa [eq]

end IU631
