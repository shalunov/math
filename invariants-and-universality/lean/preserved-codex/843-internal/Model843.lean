import Code843
import ICAD
import ICCard

open FirstOrder FirstOrder.Language IU823FO IU16410
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1200000
set_option maxRecDepth 2600
scoped instance membership842 (M : Model.{u}) : IU842.L.Structure M.obj where
  funMap := fun f => nomatch f
  RelMap := fun {n} r x => by
    obtain ⟨rfl⟩ := r
    exact M.mem (x 0) (x 1)

theorem mem842 (a b : M.obj) : IU842.e a b ↔ M.mem a b := Iff.rfl

theorem varTerm {α : Type*} {Γ : Type u} {A : Ctx M Γ}
    {v : Γ → α → M.obj} (hv : ∀ i, V A (fun a => v a i))
    (t : IU842.L.Term α) : V A (fun a => t.realize (v a)) := by
  cases t with
  | var i => exact hv i
  | func f _ => exact nomatch f

theorem formulaD {α : Type*} {k : ℕ} {Γ : Type u} {A : Ctx M Γ}
    (φ : IU842.L.BoundedFormula α k)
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
    obtain ⟨rfl⟩ := r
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

theorem binaryD {n : ℕ} (φ : IU842.L.Formula (Fin (n+2))) (p : Fin n → M.obj)
    {Γ : Type u} {A : Ctx M Γ} {x y : Γ → M.obj} (dx : V A x) (dy : V A y) :
    D A (fun a => φ.Realize (Fin.cons (x a) (Fin.cons (y a) p))) := by
  apply formulaD φ (fun a => Fin.cons (x a) (Fin.cons (y a) p)) (fun _ => ![])
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using dx
    simp only [Fin.cons_succ]
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa only [Fin.cons_zero] using dy
    simp only [Fin.cons_succ]
    exact V.const _
  · exact fun i => Fin.elim0 i

theorem succ842 (x : M.obj) : IU842.succ x (M.succ x) := by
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

theorem sameZF (M : Model.{u}) : IU842.ZF M.empty M.omega := by
  refine ⟨M.empty_spec,⟨M.infinity.1.1,fun x hx => ⟨_,M.infinity.1.2 x hx,succ842 x⟩⟩,
    ?_,fun a b h k => M.ext a b (fun x => ⟨h x,k x⟩),fun a b => ⟨_,M.pair_spec a b⟩,
    fun a => ⟨_,M.union_spec a⟩,fun a => ⟨_,M.power_spec a⟩,M.foundation,?_⟩
  · intro a ha
    apply M.infinity.2
    refine ⟨ha.1,?_⟩
    intro x hx
    obtain ⟨y,hy,hs⟩ := ha.2 x hx
    have eq : y = M.succ x := M.ext _ _ fun t => (hs t).trans (succ842 x t).symm
    exact eq ▸ hy
  intro n φ p a
  refine ⟨sep a (binaryD φ p (V.root M) (V.root M)),?_⟩
  intro h
  let r := fun x y : M.obj => φ.Realize (Fin.cons x (Fin.cons y p))
  have d := V.pick (r:=r) (V.const (A:=base M) M.empty)
    (binaryD φ p (V.root M).up (V.last _))
  obtain ⟨b,hb⟩ := IU823FO.replace a d
  refine ⟨b,fun y => (hb y).trans (exists_congr fun x => and_congr_right fun hx => ?_)⟩
  obtain ⟨z,hz,u⟩ := h x hx
  rw [pick_spec (p:=r x) hz u]
  exact ⟨fun e => e.symm ▸ hz,fun e => u _ e⟩

theorem op842 (a b p : M.obj) : IU842.op a b p ↔ p = M.ordered a b := by
  constructor
  · rintro ⟨x,y,hx,hy,hp⟩
    have e : x = M.pair a a := M.ext _ _ fun z => (hx z).trans (M.pair_spec _ _ _).symm
    have f : y = M.pair a b := M.ext _ _ fun z => (hy z).trans (M.pair_spec _ _ _).symm
    subst x y
    exact M.ext _ _ fun z => (hp z).trans (M.pair_spec _ _ _).symm
  · rintro rfl
    exact ⟨_,_,M.pair_spec _ _,M.pair_spec _ _,M.pair_spec _ _⟩

theorem edge842 (a b c : M.obj) : IU842.G a b c ↔ M.atPair a b c := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain rfl := (op842 _ _ _).mp h
    exact hp
  · exact fun h => ⟨_,h,(op842 _ _ _).mpr rfl⟩

theorem maps842 (X Y q : M.obj) :
    IU842.fn q (IU842.members X) (IU842.members Y) ↔ Maps M X Y q := by
  unfold Maps IU842.fn IU842.rel IU842.members ExistsUnique
  simp only [edge842,op842,mem842]

end IU843FO
