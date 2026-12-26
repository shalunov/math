import IU851Interface
import IU845Statement

/- The formula induction follows Model843 and Host843, here for the distinct
   binary relation symbol IU845.Sym.mem and its own ZF schemes. -/
open FirstOrder FirstOrder.Language IU823FO IU16410
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1200000
set_option maxRecDepth 2600
scoped instance membership845 (M : Model.{u}) : IU845.L.Structure M.obj where
  funMap := fun f => nomatch f
  RelMap := fun {n} r x => by
    cases r
    exact M.mem (x 0) (x 1)

theorem mem845 (a b : M.obj) : IU845.E a b ↔ M.mem a b := Iff.rfl

theorem varTerm {α : Type*} {Γ : Type u} {A : Ctx M Γ}
    {v : Γ → α → M.obj} (hv : ∀ i, V A (fun a => v a i))
    (t : IU845.L.Term α) : V A (fun a => t.realize (v a)) := by
  cases t with
  | var i => exact hv i
  | func f _ => exact nomatch f

theorem formulaD {α : Type*} {k : ℕ} {Γ : Type u} {A : Ctx M Γ}
    (φ : IU845.L.BoundedFormula α k)
    (v : Γ → α → M.obj) (w : Γ → Fin k → M.obj)
    (hv : ∀ i, V A (fun a => v a i)) (hw : ∀ i, V A (fun a => w a i)) :
    D A (fun a => φ.Realize (v a) (w a)) := by
  induction φ generalizing Γ with
  | falsum => exact D.no A
  | equal t s =>
    have h (i) : V A (fun a => Sum.elim (v a) (w a) i) := by
      cases i
      · exact hv _
      · exact hw _
    exact (varTerm h t).eq (varTerm h s)
  | rel r ts =>
    cases r
    have h (i) : V A (fun a => Sum.elim (v a) (w a) i) := by
      cases i
      · exact hv _
      · exact hw _
    exact (varTerm h (ts 0)).mem (varTerm h (ts 1))
  | imp _ _ i j => exact (i v w hv hw).imp (j v w hv hw)
  | @all n φ ih =>
    apply D.all (r:=fun a x => φ.Realize (v a) (Fin.snoc (w a) x))
    apply ih (A:=A.up) (fun a => v a.1) (fun a => Fin.snoc (w a.1) a.2) (fun i => (hv i).up)
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact V.last _
    · simp only [Fin.snoc_castSucc]
      exact (hw j).up

theorem succ845 (x : M.obj) : IU845.Succ x (M.succ x) := by
  intro t
  change M.mem t (M.sUnion (M.pair x (M.pair x x))) ↔ M.mem t x ∨ t = x
  simp only [M.union_spec,M.pair_spec]
  constructor
  · rintro ⟨a,rfl|rfl,h⟩
    · exact .inl h
    · exact .inr (((M.pair_spec _ _ _).mp h).elim id id)
  · rintro (h|h)
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,(M.pair_spec _ _ _).mpr (.inl h)⟩

theorem op845 (a b p : M.obj) : IU845.OP a b p ↔ p = M.ordered a b := by
  constructor
  · rintro ⟨x,y,hx,hy,hp⟩
    have e : x = M.pair a a := M.ext _ _ fun z => (hx z).trans (M.pair_spec _ _ _).symm
    have f : y = M.pair a b := M.ext _ _ fun z => (hy z).trans (M.pair_spec _ _ _).symm
    subst x y
    exact M.ext _ _ fun z => (hp z).trans (M.pair_spec _ _ _).symm
  · rintro rfl
    exact ⟨_,_,M.pair_spec _ _,M.pair_spec _ _,M.pair_spec _ _⟩

theorem edge845 (a b c : M.obj) : IU845.At a b c ↔ M.atPair a b c := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain rfl := (op845 _ _ _).mp h
    exact hp
  · exact fun h => ⟨_,h,(op845 _ _ _).mpr rfl⟩

theorem predD {α : Type} {Γ : Type u} {A : Ctx M Γ}
    {P : (α → M.obj) → Prop} (d : (Set.univ : Set M.obj).Definable IU845.L {x | P x}) (v : Γ → α → M.obj)
    (hv : ∀ i, V A (fun x => v x i)) : D A (fun x => P (v x)) := by
  obtain ⟨φ,e⟩ := Set.definable_iff_exists_formula_sum.mp d
  have he (x : Γ) : P (v x) ↔ φ.Realize (Sum.elim Subtype.val (v x)) :=
    Set.ext_iff.mp e (v x)
  simp only [he]
  apply formulaD φ (fun a => Sum.elim Subtype.val (v a)) (fun _ => ![])
  · rintro (a|i)
    · exact V.const _
    · exact hv _
  · exact fun i => Fin.elim0 i

theorem sameOmega (M : Model.{u}) : IU845.Omega M.omega := by
  refine ⟨⟨⟨M.empty,M.empty_spec,M.infinity.1.1⟩,fun x hx =>
    ⟨M.succ x,succ845 x,M.infinity.1.2 x hx⟩⟩,?_⟩
  rintro a ⟨⟨z,ez,za⟩,hs⟩
  have e : z = M.empty := M.ext _ _ (fun x => iff_of_false (ez x) (M.empty_spec x))
  subst z
  apply M.infinity.2
  refine ⟨za,?_⟩
  intro x hx
  obtain ⟨y,s,hy⟩ := hs x hx
  exact (show y = M.succ x from M.ext _ _ fun t => (s t).trans (succ845 x t).symm) ▸ hy

theorem host (M : Model.{u}) : IU845.ZF M.obj := by
  refine ⟨M.ext,⟨M.empty,M.empty_spec⟩,fun a b => ⟨_,M.pair_spec a b⟩,
    fun a => ⟨_,M.union_spec a⟩,fun a => ⟨_,M.power_spec a⟩,
    ⟨_,(sameOmega M).1⟩,?_,?_,?_⟩
  · rintro a ⟨x,hx⟩
    exact M.foundation a (fun h => M.empty_spec x (h ▸ hx))
  · intro a P d
    exact sep a (predD (P:=fun v : Fin 1 → M.obj => P (v 0)) d (fun t _ => t)
      (fun _ => V.root M))
  intro a R d h
  let r := fun x y : M.obj => R x y
  have dd : D (base M).up (fun a => r a.1 a.2) := by
    apply predD (A:=(base M).up) (P:=fun v : Fin 2 → M.obj => R (v 0) (v 1)) d (fun t => ![t.1,t.2])
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (V.root M).up
    rw [Subsingleton.elim j 0]
    exact V.last _
  obtain ⟨b,hb⟩ := IU823FO.replace a (V.pick (r:=r) (V.const (A:=base M) M.empty) dd)
  refine ⟨b,fun y => (hb y).trans (exists_congr fun x => and_congr_right fun hx => ?_)⟩
  obtain ⟨z,hz,u⟩ := h x hx
  rw [pick_spec (p:=r x) hz u]
  exact ⟨fun e => e.symm ▸ hz,fun e => u _ e⟩


end IU851.Join
