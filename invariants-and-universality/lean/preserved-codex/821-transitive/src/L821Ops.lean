import L821Relations

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]

theorem IFun.app1 {f : X → Y × W} (h : IFun z f) :
    IFun z (fun x => (f x).1) := (IFun.fst z _ _).comp h

theorem IFun.app2 {f : X → Y × W} (h : IFun z f) :
    IFun z (fun x => (f x).2) := (IFun.snd z _ _).comp h

theorem IFun.unique (z : ZFModel M) {f : X → Y} {P : X × Y → Prop}
    (p : IPred z P) (e : ∀ x y, P (x,y) ↔ f x = y) : IFun z f :=
  ⟨p.congr (fun _ => e _ _)⟩

theorem IFun.least {P : X × ℕ → Prop} (p : IPred z P) (ex : ∀ x, ∃ n, P (x,n))
    [DecidablePred P] (lt : IPred z (fun a : ℕ × ℕ => a.1 < a.2)) :
    IFun z (fun x => Nat.find (ex x)) := by
  let s := IFun.snd z (X × ℕ) ℕ
  let t := IFun.fst z (X × ℕ) ℕ
  have r := ((lt.pull (s.zip t.app2)).imp (p.pull (t.app1.zip s)).not).all
  refine IFun.unique z (p.and r) fun x n => ?_
  change P (x,n) ∧ (∀ i, i < n → ¬P (x,i)) ↔ Nat.find (ex x) = n
  constructor
  · exact fun h => le_antisymm (Nat.find_min' _ h.1)
      (le_of_not_gt fun l => h.2 _ l (Nat.find_spec (ex x)))
  · rintro rfl; exact ⟨Nat.find_spec (ex x), fun _ l => Nat.find_min (ex x) l⟩

theorem IFun.memOf {f : X → Y} {g : X → W} (a : IFun z f) (b : IFun z g) :
    IPred z (fun x => tag M (f x) ∈ tag M (g x)) := by
  have r : IPred z (fun p : Y × W => tag M p.1 ∈ tag M p.2) :=
    IPred.binaryTest z [] (by simp) (fun x y => x ∈ y)
      ((here _).lift.mem (here _)) (fun _ _ => Iff.rfl)
  exact r.pull (a.zip b)

theorem IFun.inSet {f : X → Y} (a : IFun z f) {u : Z} (hu : u ∈ M) :
    IPred z (fun x => tag M (f x) ∈ u) := by
  have r : IPred z (fun y : Y => tag M y ∈ u) :=
    IPred.of_test z [u] (by simp [hu]) (fun y => y ∈ u)
      ((here _).mem (param (v:=[u]) hu 0 (by simp) rfl).lift) fun _ => Iff.rfl
  exact r.pull a

theorem IFun.atPlay {p : X → IP M} {n : X → ℕ} (h : IFun z p) (k : IFun z n) :
    IFun z (fun x => (p x).val (n x)) := by
  apply IFun.unique z (((k.up ℕ).zip (IFun.snd z X ℕ)).memOf (h.up ℕ))
  intro x i
  exact (mem_graph (fun j => nat ((p x).val j)) (n x) (nat i)).trans nat_injective.eq_iff

theorem IFun.atReal {p : X → IC M} {n : X → ℕ} (h : IFun z p) (k : IFun z n) :
    IPred z (fun x => (p x).val (n x) = true) :=
  (k.memOf h).congr fun _ => mem_real _ _

theorem IFun.strat {s : List ℕ → ℕ} (z : ZFModel M) (hs : strategyCode s ∈ M) :
    IFun z s := by
  apply IFun.unique z ((IFun.id z (List ℕ × ℕ)).inSet hs)
  intro x i
  exact (strategy_entry s x (nat i)).trans nat_injective.eq_iff

theorem IFun.relates {f g : X → IC M} (h : IFun z f) (k : IFun z g)
    {R : Z} (r : R ∈ M) : IPred z (fun x => holds R (f x).val (g x).val) :=
  (h.zip k).inSet r

variable {f g : X → ℕ}

theorem IFun.lt (a : IFun z f) (b : IFun z g) : IPred z (fun x => f x < g x) :=
  (a.memOf b).congr fun _ => nat_nat
theorem IFun.le (a : IFun z f) (b : IFun z g) : IPred z (fun x => f x ≤ g x) :=
  (b.lt a).not.congr fun _ => not_lt

theorem arith_op (z : ZFModel M) {op : ℕ → ℕ → ℕ} {F : Z → Z → Z → Prop}
    (p : Arith M F) (e : ∀ i j, ∀ {b}, b ∈ M → (F (nat i) (nat j) b ↔ nat (op i j) = b)) :
    IFun z (fun d : ℕ × ℕ => op d.1 d.2) := by
  let v := [nat 0]
  apply IFun.test z _ v (by simp [v,z.nat_mem]) (fun t b =>
    ∃ i ∈ M, ∃ j ∈ M, t = pair i j ∧ F i j b)
  · let C := root M v
    let D := C.more.more.more
    apply existsIn
    apply existsIn
    exact (C.more.here.lift.lift.lift.eq (D.here.lift.opair D.more.here z)).conj
      (p D.here.lift D.more.here C.more.more.here.lift.lift
        (param (v:=v) (z.nat_mem 0) 0 (by simp [v]) rfl).lift.lift.lift.lift.lift)
  rintro ⟨i,j⟩ b
  constructor
  · rintro ⟨u,_,w,_,h,q⟩
    change pair (nat i) (nat j) = pair u w at h
    obtain ⟨rfl,rfl⟩ := pair_injective h
    exact nat_injective ((e i j (z.nat_mem b)).mp q)
  · rintro rfl
    exact ⟨_,z.nat_mem i,_,z.nat_mem j,rfl,(e i j (z.nat_mem _)).mpr rfl⟩

theorem IFun.add (a : IFun z f) (b : IFun z g) : IFun z (fun x => f x + g x) :=
  (arith_op z (op:=Nat.add) (plus_arith z) (plus_iff z)).comp (a.zip b)

theorem IFun.mul (a : IFun z f) (b : IFun z g) : IFun z (fun x => f x * g x) :=
  (arith_op z (op:=Nat.mul) (times_arith z) (times_iff z)).comp (a.zip b)

theorem IFun.npair (a : IFun z f) (b : IFun z g) :
    IFun z (fun x => Nat.pair (f x) (g x)) :=
  (arith_op z (op:=Nat.pair) (shell_arith z) (shell_iff z)).comp (a.zip b)

theorem IFun.split (a : IFun z f) : IFun z (fun x => (f x).unpair) := by
  let d := IFun.snd z X (ℕ × ℕ)
  apply IFun.unique z ((a.up (ℕ × ℕ)).equal (d.app1.npair d.app2))
  rintro x ⟨i,j⟩
  change f x = Nat.pair i j ↔ (f x).unpair = (i,j)
  exact ⟨fun h => by rw [h,Nat.unpair_pair],fun h => (Nat.pair_eq_of_unpair_eq h).symm⟩

def NextVia (M a t u : Z) := ∃ x ∈ M, ∃ G ∈ M, a = pair x G ∧ pair (pair x t) u ∈ G

theorem next_via (z : ZFModel M) : Arith M (NextVia M) := by
  intro C A T U a t u _
  unfold NextVia
  apply existsIn
  apply existsIn
  exact (a.lift.lift.eq (C.here.lift.opair C.more.here z)).conj
    (((C.here.lift.opair t.lift.lift z).opair u.lift.lift z).mem C.more.here)

theorem IFun.iter {init : X → Y} {step : X × Y → Y} {p : X → ℕ → Y}
    (a : IFun z init) (b : IFun z step)
    (base : ∀ x, p x 0 = init x) (rec : ∀ x i, p x (i+1) = step (x,p x i)) :
    IFun z (fun d : X × ℕ => p d.1 d.2) := by
  let v := [table M init,table M step,nat 0]
  apply IFun.test z _ v (by simp [v,a.mem,b.mem,z.nat_mem]) (fun t y =>
    ∃ x ∈ M, ∃ i ∈ M, t = pair x i ∧ ∃ r ∈ M, pair x r ∈ table M init ∧
    iteration M (NextVia M) (pair x (table M step)) r i y)
  · let C := root M v
    let D := C.more.more.more
    have I := param (v:=v) a.mem 0 (by simp [v]) rfl
    have G := param (v:=v) b.mem 1 (by simp [v]) rfl
    have o := param (v:=v) (z.nat_mem 0) 2 (by simp [v]) rfl
    apply existsIn
    apply existsIn
    apply Expresses.conj (C.more.here.lift.lift.lift.eq (D.here.lift.opair D.more.here z))
    apply existsIn
    exact ((D.here.lift.lift.opair D.more.more.here z).mem I.lift.lift.lift.lift.lift.lift).conj
      (iterationFormula z (next_via z)
        (D.here.lift.lift.opair G.lift.lift.lift.lift.lift.lift z) D.more.more.here
        D.more.here.lift C.more.more.here.lift.lift.lift o.lift.lift.lift.lift.lift.lift)
  rintro ⟨x,n⟩ y
  have advance (i : ℕ) (u : Z) (_ : u ∈ M) :
      NextVia M (pair (tag M x) (table M step)) (tag M (p x i)) u ↔
        tag M (p x (i+1)) = u := by
    rw [rec]
    constructor
    · rintro ⟨w,_,G,_,h,t⟩
      obtain ⟨rfl,rfl⟩ := pair_injective h
      exact (table_eq (M:=M) (x:=(x,p x i)) (f:=step)).mp t
    · exact fun e => ⟨_,tag_mem z x,_,b.mem,rfl,(table_eq (x:=(x,p x i))).mpr e⟩
  have aux := iteration_iff z (p:=fun i => tag M (p x i)) (fun _ => tag_mem z _)
    advance n (tag_mem z y)
  rw [base,tag_inj.eq_iff] at aux
  constructor
  · rintro ⟨u,_,j,_,h,w,_,t,r⟩
    obtain ⟨rfl,rfl⟩ := pair_injective h
    obtain rfl := table_eq.mp t
    exact aux.mp r
  · exact fun e => ⟨_,tag_mem z x,_,z.nat_mem n,rfl,_,tag_mem z (init x),
      table_eq.mpr rfl,aux.mpr e⟩

theorem IFun.pow2 (a : IFun z f) : IFun z (fun x => 2^(f x) : X → ℕ) := by
  have t := IFun.iter (p:=fun _ : X => fun n => (2:ℕ)^n) (IFun.const z X (1:ℕ))
    ((IFun.snd z X ℕ).mul (IFun.const z _ (2:ℕ))) (fun _ => rfl) (fun _ _ => pow_succ _ _)
  exact t.comp ((IFun.id z X).zip a)

end IU821Internal

