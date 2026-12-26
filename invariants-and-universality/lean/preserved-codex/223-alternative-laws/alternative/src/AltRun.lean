import AltRoute
open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical ENNReal
noncomputable section
namespace IU223.Alt

set_option maxHeartbeats 200000
set_option maxRecDepth 1000
variable {M : U} {Z : TransitiveZF M} {α : Type*} {A : Box Z α}
variable {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}


abbrev State (Z : TransitiveZF M) := Event Z × Event Z
abbrev states (Z : TransitiveZF M) := (events Z).prod (events Z)
abbrev times (K : ListIndex Z J) := K.box.prod (N Z)
abbrev args (K : ListIndex Z J) := (times K).prod (states Z)

def survives (b : Event Z) (x : R M) := real x.val ∈ b.val

def dropAt {p : α → R M → Prop} (d : Pred A p) (a : α) := event (atPoint d a)

theorem drop_graph {p : α → R M → Prop} (d : Pred A p) :
    V A (fun a => (events Z).c (dropAt d a)) := make_code (p:=p) d

theorem drop_iff {p : α → R M → Prop} (d : Pred A p) (a : α) (x : R M) :
    survives (dropAt d a) x ↔ p a x := codeSet_spec (p:=p a) x

theorem states_inj (Z : TransitiveZF M) : Function.Injective (states Z).c := by
  intro x y e
  have h : pair x.1.val x.2.val = pair y.1.val y.2.val := e
  exact Prod.ext (Subtype.ext (ZFSet.pair_injective h).1) (Subtype.ext (ZFSet.pair_injective h).2)

theorem advance {b : State Z} {s : (J × ℕ) × State Z → State Z}
    (h : V (args K) (fun a => (states Z).c (s a))) :
    ∃ r : J × ℕ → State Z, V (times K) (fun a => (states Z).c (r a)) ∧
      (∀ j, r (j,0) = b) ∧ ∀ j n, r (j,n+1) = s ((j,n),r (j,n)) := by
  let r (p : J × ℕ) := Nat.rec (motive:=fun _ => State Z) b (fun i a => s ((p.1,i),a)) p.2
  refine ⟨r,?_,fun _ => rfl,fun _ _ => rfl⟩
  apply V.iter (A:=times K) (states Z) (states_inj Z) (n:=Prod.snd) (b:=fun _ => b)
    (s:=fun p i a => s ((p.1,i),a)) (Num.last _) (V.const ((states Z).mem b))
  exact h.comp (B:=((times K).prod (N Z)).prod (states Z)) (r:=fun p => ((p.1.1.1,p.1.2),p.2))
    (((((V.fst K.box (N Z)).up (N Z)).pairing (V.snd (times K) (N Z))).up
       (states Z)).pairing (V.snd _ _))

theorem unique_slot {p r : ℕ → R M → Prop}
    (step : ∀ n x, r (n+1) x ↔ r n x ∧ ¬ p n x) (sub : ∀ n x, p n x → r n x) :
    ∀ i j x, p i x → p j x → i = j := by
  have f (i j : ℕ) (x : R M) (hi : p i x) (hj : p j x) : ¬ i < j := by
    intro lt
    have k : ∀ n, i < n → ¬ r n x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro l h
        obtain ⟨a,b⟩ := (step n x).mp h
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with e|e
        · exact ih e a
        · exact b (e ▸ hi)
    exact k j lt (sub j x hj)
  exact fun i j x hi hj => le_antisymm (le_of_not_gt (f j i x hj hi)) (le_of_not_gt (f i j x hi hj))

def leftLabel (f : Raw K) : Label (args K) where
  get a x := route Z a.1.2 ((pad f).get a.1.1 x)
  graph := by
    have n := ((Num.last K.box).up (states Z)).up (Re Z)
    apply vroute (x:=fun t => (pad f).get t.1.1.1 t.2) n
    exact (pad f).code (A:=(args K).prod (Re Z)) (j:=fun t => t.1.1.1) (x:=Prod.snd)
      (((V.fst K.box (N Z)).up (states Z)).up (Re Z)) (V.snd _ _)
  free := fun _ _ _ h => congrArg _ (congrArg (f.get _) h)

def rightLabel (g : Raw K) : Label (args K) where
  get a y := (pad g).get a.1.1 y
  graph := (pad g).code (A:=(args K).prod (Re Z)) (j:=fun t => t.1.1.1) (x:=Prod.snd)
    (((V.fst K.box (N Z)).up (states Z)).up (Re Z)) (V.snd _ _)
  free := fun _ _ _ h => congrArg (g.get _) h

def separate (f g : Raw K) (u v : J × ℕ → R M → Prop) :=
  ∀ j x y, (¬ ∃ i, u (j,i) x) → (¬ ∃ i, v (j,i) y) →
    deg M (f.get j x).val ≠ deg M (g.get j y).val

structure Schedule (f g : Raw K) where
  u : J × ℕ → R M → Prop
  v : J × ℕ → R M → Prop
  hu : Pred (times K) u
  hv : Pred (times K) v
  du : ∀ j m n x, u (j,m) x → u (j,n) x → m = n
  dv : ∀ j m n x, v (j,m) x → v (j,n) x → m = n
  rates : ∀ j n, Same (Z:=Z) (fun x => route Z n (f.get j x)) (g.get j) (u (j,n)) (v (j,n))
  sep : separate f g u v

theorem run (T : Splitting Z) (f g : Raw K) : Nonempty (Schedule (pad f) (pad g)) := by
  let p (a : (J × ℕ) × State Z) := survives a.2.1
  let q (a : (J × ℕ) × State Z) := survives a.2.2
  have x := V.snd (args K) (Re Z)
  have u := (V.snd (times K) (states Z))
  have dp : Pred (args K) p := x.mem (((V.fst (events Z) (events Z)).comp
    (r:=Prod.snd) (B:=args K) u).up (Re Z))
  have dq : Pred (args K) q := x.mem (((V.snd (events Z) (events Z)).comp
    (r:=Prod.snd) (B:=args K) u).up (Re Z))
  obtain ⟨a,b,da,db,step⟩ := split_pieces T (args K) (leftLabel f) (rightLabel g) dp dq
  have d : Pred (args K) (fun t z => p t z ∧ ¬ a t z) := dp.and da.not
  have e : Pred (args K) (fun t z => q t z ∧ ¬ b t z) := dq.and db.not
  let start := event (all_coded Z)
  obtain ⟨r,dr,init,rec'⟩ := advance (K:=K) (b:=(start,start))
    (s:=fun t => (dropAt d t,dropAt e t)) ((drop_graph d).pairing (drop_graph e))
  let arg (t : J × ℕ) := (t,r t)
  have k := (((V.self (times K)).pairing dr).up (Re Z)).pairing (V.snd (times K) (Re Z))
  have dl := da.comp (B:=(times K).prod (Re Z)) (r:=fun t => (arg t.1,t.2)) k
  have dh := db.comp (B:=(times K).prod (Re Z)) (r:=fun t => (arg t.1,t.2)) k
  have l (j : J) (n : ℕ) (z : R M) : p (arg (j,n+1)) z ↔ p (arg (j,n)) z ∧ ¬ a (arg (j,n)) z := by
    change survives (r (j,n+1)).1 z ↔ _
    rw [rec']
    exact drop_iff d _ _
  have h (j : J) (n : ℕ) (z : R M) : q (arg (j,n+1)) z ↔ q (arg (j,n)) z ∧ ¬ b (arg (j,n)) z := by
    change survives (r (j,n+1)).2 z ↔ _
    rw [rec']
    exact drop_iff e _ _
  refine ⟨⟨fun t => a (arg t),fun t => b (arg t),dl,dh,?_,?_,fun j n => (step (arg (j,n))).2.2.1,?_⟩⟩
  · intro j
    exact unique_slot (p:=fun n => a (arg (j,n))) (r:=fun n => p (arg (j,n))) (l j) (fun _ => (step _).1)
  · intro j
    exact unique_slot (p:=fun n => b (arg (j,n))) (r:=fun n => q (arg (j,n))) (h j) (fun _ => (step _).2.1)
  · intro j z y hz hy eq
    obtain ⟨n,hn⟩ := (cover Z _ _).mpr eq
    apply (step (arg (j,n))).2.2.2 z y _ _ (fun k => hz ⟨n,k⟩) (fun k => hy ⟨n,k⟩) (route_spec hn)
    · clear hn
      induction n with
      | zero =>
        change survives (r (j,0)).1 z
        rw [init]
        exact (codeSet_spec (p:=fun _ => True) z).mpr trivial
      | succ i ih => exact (l j i z).mpr ⟨ih,fun k => hz ⟨i,k⟩⟩
    · clear hn
      induction n with
      | zero =>
        change survives (r (j,0)).2 y
        rw [init]
        exact (codeSet_spec (p:=fun _ => True) y).mpr trivial
      | succ i ih => exact (h j i y).mpr ⟨ih,fun k => hy ⟨i,k⟩⟩

end IU223.Alt
