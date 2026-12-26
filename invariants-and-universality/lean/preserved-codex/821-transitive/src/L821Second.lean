import L821First

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

def pairsOf (x y : Tape) : ℕ → ℕ := fun k => bitsCode (x k,y k)

theorem IFun.pairStream {f g : X → IC M} (a : IFun z f) (b : IFun z g) :
    IFun z (fun p : X × ℕ => pairsOf (f p.1).val (g p.1).val p.2) := by
  let i := IFun.snd z X ℕ
  have h := ((a.up ℕ).atReal i).asDigit.npair ((b.up ℕ).atReal i).asDigit
  refine h.congr fun p => ?_
  simp [pairsOf,bitsCode]

theorem pairs_internal (z : ZFModel M) (x y : IC M) : playIn M (pairsOf x.val y.val) := by
  let a := IFun.fst z (IC M) (IC M)
  let b := IFun.snd z (IC M) (IC M)
  exact ((a.pairStream b).comp ((IFun.const z ℕ (x,y)).zip (IFun.id z ℕ))).play

def withBits (s : List ℕ → ℕ) (x y : Tape) := run s (pairsOf x y) true

theorem second_xy (s : List ℕ → ℕ) (x y : Tape) :
    evenX (withBits s x y) = x ∧ evenY (withBits s x y) = y := by
  have r (n) : bitsOf (withBits s x y (2*n)) = (x n,y n) := by
    have e : withBits s x y (2*n) = pairsOf x y n := run_against _ _ true n
    rw [e,pairsOf,bits_restore]
  exact ⟨funext fun _ => congrArg Prod.fst (r _),funext fun _ => congrArg Prod.snd (r _)⟩

def secondGame (s : List ℕ → ℕ) : SelectionMeasureII :=
  fun n p => readBan (run s
    (fun j => if l : j < n+1 then bitsCode (p ⟨j,l⟩) else 0) true (2*n+1))

theorem second_history (s : List ℕ → ℕ) (x y : Tape) (n : ℕ) :
    secondGame s n (fun i => (x i,y i)) = oddB (withBits s x y) n := by
  unfold secondGame oddB withBits
  apply congrArg readBan
  apply run_response (side:=true) n
  intro k l
  change 2*k+0 < 2*n+1 at l
  simp [show k < n+1 by omega,pairsOf]

def IIWins (M R : Z) (A : Basis) (b : ℕ → ℕ) (s : List ℕ → ℕ) :=
  ∀ p, playIn M p → follows s true p → ¬Solovay R A b p

theorem second_legal (z : ZFModel M) {R : Z} {A : Basis} {b : ℕ → ℕ}
    {s : List ℕ → ℕ} (h : strategyCode s ∈ M) (win : IIWins M R A b s)
    (n : ℕ) (p : Fin (n+1) → Bool × Bool) :
    fairHaar (secondGame s n p).carrier ≤ scale b n := by
  classical
  let q := fun j => if l : j < n+1 then bitsCode (p ⟨j,l⟩) else 0
  have m : playIn M q := eventually_internal z (n+1) 0 fun _ l => dite_eq_right (not_lt.mpr l)
  have e := win _ (run_internal z h m true) (run_follows _ _ _)
  exact (not_imp.mp e).1 n

def danger (M : Z) (s : List ℕ → ℕ) (n : ℕ) : Basis :=
  fun w => ∃ x y : IC M, w ∈ oddB (withBits s x.val y.val) n

theorem danger_internal (z : ZFModel M) {s : List ℕ → ℕ} (h : strategyCode s ∈ M) :
    IPred z (fun p : ℕ × Word => danger M s p.1 p.2) := by
  let x := IFun.snd z (ℕ × Word) (IC M)
  let y := IFun.snd z ((ℕ × Word) × IC M) (IC M)
  let i := ((IFun.fst z ℕ Word).up (IC M)).up (IC M)
  let w := ((IFun.snd z ℕ Word).up (IC M)).up (IC M)
  let X := ((ℕ × Word) × IC M) × IC M
  obtain ⟨q,hq,eq⟩ := IFun.stream (f:=fun d : X =>
    pairsOf d.1.2.val d.2.val) ((x.up (IC M)).pairStream y)
  have j := ((IFun.const z X (2:ℕ)).mul i).add (IFun.const z _ (1:ℕ))
  have r := ((((IFun.strat z h).runDigit true).comp (hq.zip j)).inBan w)
  have u : IPred z (fun d : X =>
      d.1.1.2 ∈ oddB (withBits s d.1.2.val d.2.val) d.1.1.1) := by
    apply r.congr
    intro d
    change d.1.1.2 ∈ readBan (run s (q d).val true (2*d.1.1.1+1)) ↔ _
    rw [eq]; exact Iff.rfl
  exact u.ex.ex

theorem danger_bound (z : ZFModel M) {R : Z} {A : Basis} {b : ℕ → ℕ}
    {s : List ℕ → ℕ} (h : strategyCode s ∈ M) (win : IIWins M R A b s)
    (n : ℕ) :
    fairHaar (basicOpen (danger M s n)) ≤ (4:ℝ≥0∞)^(n+1) * scale b n := by
  let U := fun p : Fin (n+1) → Bool × Bool => (secondGame s n p).carrier
  have sub : basicOpen (danger M s n) ⊆ ⋃ p, U p := by
    rintro t ⟨w,⟨x,y,a⟩,m⟩
    refine Set.mem_iUnion.mpr ⟨fun i => (x.val i,y.val i),?_⟩
    unfold U
    rw [second_history]
    exact ClopenCode.carrier_mem.mpr ⟨w,a,m⟩
  refine ((MeasureTheory.measure_mono sub).trans (MeasureTheory.measure_iUnion_le _)).trans
    ((ENNReal.tsum_le_tsum (second_legal z h win n)).trans_eq ?_)
  simp [tsum_fintype,Finset.sum_const,Fintype.card_prod]

theorem no_second (z : ZFModel M) {R : Z} {A : Basis} {b : ℕ → ℕ}
    (tot : Total M R) (ha : pool M A ∈ M)
    (budget : (∑' n, (4:ℝ≥0∞)^(n+1)*scale b n) < fairHaar (basicOpen A)ᶜ)
    {s : List ℕ → ℕ} (h : strategyCode s ∈ M) (win : IIWins M R A b s) : False := by
  let U := fun n => basicOpen (danger M s n)
  let V := fun n => basicOpen (fun w => A w ∨ danger M s n w)
  have m : openSequence M V := by
    have i : IPred z A := ⟨ha⟩
    exact ((i.pull (IFun.snd z ℕ Word)).or (danger_internal z h)).toOpen
  have sm : fairHaar (⋃ i, U i) < fairHaar (basicOpen A)ᶜ :=
    ((MeasureTheory.measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum (danger_bound z h win))).trans_lt budget
  have ex : ∃ x, ∀ n, x ∉ V n := by
    by_contra! f
    have sub : (basicOpen A)ᶜ ⊆ ⋃ i, U i := by
      intro x hx
      obtain ⟨i,w,a,t⟩ := f x
      rcases a with l|r
      · exact (hx ⟨w,l,t⟩).elim
      exact Set.mem_iUnion.mpr ⟨i,w,r,t⟩
    exact sm.not_ge (MeasureTheory.measure_mono sub)
  obtain ⟨u,eu⟩ := ex
  obtain ⟨x,hx,e⟩ := reflect_avoidance z m eu
  obtain ⟨y,hy,r⟩ := tot _ hx
  have p := pairs_internal z ⟨x,hx⟩ ⟨y,hy⟩
  apply win _ (run_internal z h p true) (run_follows _ _ _)
  change Solovay R A b (withBits s x y)
  rw [Solovay,(second_xy s x y).1,(second_xy s x y).2]
  refine fun _ => ⟨?_,r,?_⟩
  · rintro ⟨w,l,t⟩
    exact e 0 ⟨w,Or.inl l,t⟩
  · intro i d
    obtain ⟨w,a,t⟩ := ClopenCode.carrier_mem.mp d
    exact e i ⟨w,Or.inr ⟨⟨x,hx⟩,⟨y,hy⟩,a⟩,t⟩

theorem first_wins (z : ZFModel M) (ad : AD M) {R : Z} {A : Basis} {b : ℕ → ℕ}
    (r : R ∈ M) (tot : Total M R) (ha : pool M A ∈ M) (hb : playIn M b)
    (budget : (∑' n, (4:ℝ≥0∞)^(n+1)*scale b n) < fairHaar (basicOpen A)ᶜ) :
    ∃ s, strategyCode s ∈ M ∧ IWins M R A b s := by
  obtain ⟨i,s,h,w⟩ := solovay_determined z ad r ha hb
  cases i
  · exact ⟨s,h,fun p hp f => (w _ hp f).mpr rfl⟩
  · exact (no_second z tot ha budget h (fun _ hp f t => Bool.noConfusion ((w _ hp f).mp t))).elim

end IU821Internal

