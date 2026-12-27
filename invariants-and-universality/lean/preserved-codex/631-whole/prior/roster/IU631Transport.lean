import IU631Tags
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
namespace Iso
variable (I : Iso M Z)
variable {κ : Ordinal.{0}} {b : Tag κ → ℕ} {w : U}
variable (h : κ.toZFSet ∈ L)


abbrev Pair (L : U) (κ : Ordinal.{0}) := QuotM L × Tag κ

def code (x : Pair L κ) : M.obj := I.inn ((X Z h).mem x)

theorem codeOut (x : Pair L κ) : I.out (I.code h x) = (X Z h).c x := I.back _

theorem codeInj : Function.Injective (I.code h) := by
  intro x y e
  exact IU631.xi Z h (by rw [← I.codeOut,← I.codeOut,e])

theorem coord (x : Real M) (a : Tag κ) :
    M.ordered (cls x) (I.tag h a) = I.code h (q (I.projectReal x),a) := by
  apply I.inj
  rw [I.ordered,I.quotient,I.tagOut,I.codeOut]
  rfl

theorem allPairs (t) : AllPairs M (I.inn h) t ↔ ∃ x, t = I.code h x := by
  constructor
  · rintro ⟨a,x,k,rfl⟩
    obtain ⟨r,rfl⟩ := (I.tags _ _).mp k
    exact ⟨_,I.coord _ _ _⟩
  · rintro ⟨⟨u,a⟩,rfl⟩
    obtain ⟨x,rfl⟩ := IU631.q_onto L u
    refine ⟨I.tag h a,I.embedReal x,(I.tags _ _).mpr ⟨_,rfl⟩,?_⟩
    rw [I.coord,I.project_embed]

theorem full {P A H : M.obj} (p : ∀ t, M.mem t P ↔ AllPairs M (I.inn h) t)
    (s : M.sub A P) (bh : Bijection M P A H) :
    IU631.Full (X Z h) {x | M.mem (I.code h x) A} := by
  have a (x) : M.mem (I.code h x) P :=
    (p _).mpr ((I.allPairs _ _).mpr ⟨x,rfl⟩)
  have dest {x y} (e : M.mem (M.ordered x y) H) : M.mem x P ∧ M.mem y A := by
    obtain ⟨t,v,hp,ha,eq⟩ := bh.1 _ e
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
    exact ⟨hp,ha⟩
  have unique {x y} (e : M.mem (M.ordered x y) H) : read M H x = y := by
    obtain ⟨v,_,u⟩ := bh.2.1 _ (dest e).1
    exact pick_spec (p:=M.atPair H x) e fun z hz => (u _ hz).trans (u _ e).symm
  have ev (x) : M.mem (M.ordered (I.code h x) (read M H (I.code h x))) H := by
    obtain ⟨y,hy,_⟩ := bh.2.1 _ (a x)
    rwa [unique hy]
  have decoded (x) : ∃ y, read M H (I.code h x) = I.code h y :=
    (I.allPairs _ _).mp ((p _).mp (s _ (dest (ev x)).2))
  let f := fun x => (decoded x).choose
  have eq (x) : read M H (I.code h x) = I.code h (f x) := (decoded x).choose_spec
  have edge (x) : M.mem (M.ordered (I.code h x) (I.code h (f x))) H := by
    rw [← eq]
    exact ev x
  refine ⟨f,⟨I.out H,I.inside H,?_⟩,?_,?_⟩
  · intro x t
    dsimp only
    rw [← I.codeOut,← I.codeOut]
    constructor
    · intro g
      obtain ⟨u,eu,hu⟩ := I.onto g
      obtain ⟨z,v,_,_,rfl⟩ := bh.1 _ hu
      rw [I.ordered] at eu
      obtain ⟨e,r⟩ := ZFSet.pair_injective eu
      have k := I.inj e
      subst z
      rw [← r,← unique hu,eq]
    · rintro rfl
      rw [← I.ordered,← I.elem]
      exact edge _
  · intro x y e
    obtain ⟨v,_,u⟩ := bh.2.2 _ (dest (edge y)).2
    exact I.codeInj _ ((u _ (by rw [← e]; exact edge x)).trans (u _ (edge y)).symm)
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (dest (edge y)).2
    · intro hx
      obtain ⟨v,hv,_⟩ := bh.2.2 _ hx
      obtain ⟨y,rfl⟩ := (I.allPairs _ _).mp ((p _).mp (dest hv).1)
      exact ⟨y,I.codeInj _ ((eq y).symm.trans (unique hv))⟩

end Iso
end IU631FO
