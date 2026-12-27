import IU631Priorities
open IU823 IU631
open IU823FO (Model)
open IU631FO (Iso)
open ZFSet (pair)
open InvariantsUniversality.Chapter6
noncomputable section
namespace IU631Final
open scoped Classical
set_option maxHeartbeats 480000
set_option maxRecDepth 4000
universe u v w
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
variable {α : Type v} {β : Type w} {A : Box Z α} {B : Box Z β}
variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ L} {n : ℕ}


namespace Palette
variable (p : Palette Z)
def query (x : Fin n → Point L) (i : Fin 3 → Fin n) : Color L :=
  p.paint (fun j => (x (i j)).1)

def Win (x : Fin n → Point L) (y : Point L) :=
  ∃ i, (p.query x i).1 = y ∧ ∀ j, (p.query x i).2 ≤ (p.query x j).2 → (p.query x j).1 = y

theorem unique (x : Fin n → Point L) (y z) (h : p.Win x y) (k : p.Win x z) : y = z := by
  obtain ⟨i,a,b⟩ := h
  obtain ⟨j,c,d⟩ := k
  rcases le_total (p.query x i).2 (p.query x j).2 with e|e
  · exact (b _ e).symm.trans c
  · exact a.symm.trans (d _ e)

theorem same (x z : Fin n → Point L) (e : bag (XO Z) x = bag (XO Z) z) (y) :
    p.Win x y ↔ p.Win z y := by
  have f (x z : Fin n → Point L) (r : bag (XO Z) x = bag (XO Z) z) (i : Fin 3 → Fin n) :
      ∃ j, p.query x i = p.query z j := by
    choose k hk using sameBag (xi Z _) r
    exact ⟨k ∘ i,congrArg p.paint (funext fun l => congrArg Prod.fst (hk (i l)))⟩
  have tr (x z : Fin n → Point L) (r : bag (XO Z) x = bag (XO Z) z) (w : p.Win x y) :
      p.Win z y := by
    obtain ⟨i,a,b⟩ := w
    obtain ⟨j,h⟩ := f _ _ r i
    refine ⟨j,by rw [← h,a],?_⟩
    intro u
    obtain ⟨v,k⟩ := f _ _ r.symm u
    rw [k,← h]
    exact b v
  exact ⟨tr _ _ e,tr _ _ e.symm⟩

theorem queryV (i : Fin 3 → Fin n) :
    V (vec (XO Z) n) (fun x => (Values Z).c (p.query x i)) := by
  apply p.internal.comp (B:=vec (XO Z) n) (r:=fun x j => (x (i j)).1)
  apply pack
  intro j
  exact (V.fst (Q Z) (K Z (omegaMem Z))).comp (B:=vec (XO Z) n) (r:=fun x => x (i j)) (entry (XO Z) (i j))

theorem winD (n : ℕ) :
    D ((vec (XO Z) n).prod (XO Z)) (fun a => p.Win a.1 a.2) := by
  let T := vec (XO Z) n
  have out (i : Fin 3 → Fin n) : D (T.prod (XO Z))
      (fun a => (p.query a.1 i).1 = a.2) :=
    ((((V.fst (XO Z) (N Z)).comp (r:=fun x => p.query x i)
      (p.queryV i)).up _).eq (V.snd _ _)).congr fun _ => (xi Z _).eq_iff
  have rank (i : Fin 3 → Fin n) : Num T (fun a => (p.query a i).2) :=
    (V.snd (XO Z) (N Z)).comp (r:=fun x => p.query x i) (p.queryV i)
  unfold Win
  apply anyF
  intro i
  apply (out i).and
  apply everyF
  intro j
  exact (((rank i).le (rank j)).up _).imp (out j)

theorem realize (n : ℕ) (hit : ∀ A, Full (XO Z) A → ∀ y, ∃ x : Fin n → Point L,
    Function.Injective x ∧ (∀ i, x i ∈ A) ∧ p.Win x y) : Positive Z (omegaMem Z) n := by
  obtain ⟨a⟩ := qNonempty Z
  let T := XO Z
  have ext' (x z : Fin n → Point L) (_ : Function.Injective x)
      (_ : Function.Injective z) (e : graph T x = graph T z) (y) :
      p.Win x y ↔ p.Win z y := by
    have eq : x = z := by
      funext i
      apply xi Z _
      apply (atGraph (B:=T) (f:=x) (i:=i)).mp
      rw [e]
      exact atGraph.mpr rfl
    rw [eq]
  have u := fun (x : Fin n → Point L) (_ : Function.Injective x) => p.unique x
  obtain ⟨w,hw,ew⟩ := totalize (R:=p.Win) (injD T (xi Z _) n) (V.self (vec T n))
    (xi Z _) (a,numTag 0) (p.winD n) ext' u
  obtain ⟨g,hg,eg⟩ := totalize (R:=p.Win) (injD T (xi Z _) n) (bagV T n)
    (xi Z _) (a,numTag 0) (p.winD n) (fun x z _ _ => p.same x z) u
  refine ⟨⟨w,hw,?_⟩,g,hg,?_⟩
  · intro A ha y
    obtain ⟨x,i,s,k⟩ := hit _ ha y
    exact ⟨x,i,s,ew _ i y k⟩
  · intro A ha y
    obtain ⟨x,i,s,k⟩ := hit _ ha y
    exact ⟨x,i,s,eg _ i y k⟩
end Palette

end IU631Final
