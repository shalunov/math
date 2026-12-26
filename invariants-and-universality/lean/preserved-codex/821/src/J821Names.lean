import J821Uniform
open IU16410 IU823FO
noncomputable section
namespace IU821FO.Uniform
universe u
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {p q : ∀ M : Model.{u}, E M → Prop}
variable {f g : ∀ M : Model.{u}, E M → M.obj}
variable {i j : ∀ M : Model.{u}, E M → N M}
variable {x y : ∀ M : Model.{u}, E M → Real M}

theorem T.spec {r : ∀ M : Model.{u}, E M → M.obj → Prop}
    (d : U fun M s => r M (tail s) (s 0))
    (e : ∀ M s x, r M s x ↔ x = f M s) : T f :=
  d.change fun M s => e M (tail s) (s 0)
theorem T.byMem {r : ∀ M : Model.{u}, E M → M.obj → Prop}
    (d : U fun M s => r M (tail s) (s 0))
    (e : ∀ M s x, M.mem x (f M s) ↔ r M s x) : T f := by
  apply T.spec (r:=fun M s y => ∀ z, M.mem z y ↔ r M s z)
  · apply U.all
    exact ((T.at 0).mem (T.at 1)).iff (d.rename (top Nat.succ))
  · intro M s y
    exact ⟨fun h => M.ext _ _ fun z => (h z).trans (e M s z).symm,by rintro rfl; exact e _ _⟩
theorem T.pair (a : T f) (b : T g) :
    T fun M s => M.pair (f M s) (g M s) :=
  T.byMem (r:=fun M s z => z = f M s ∨ z = g M s) (U.or a b) (fun M _ => M.pair_spec _ _)
theorem T.ord (a : T f) (b : T g) :
    T fun M s => M.ordered (f M s) (g M s) := (a.pair a).pair (a.pair b)
theorem T.su (a : T f) : T fun M s => M.sUnion (f M s) := by
  apply T.byMem (r:=fun M s z => ∃ b, M.mem b (f M s) ∧ M.mem z b) _ (fun M _ => M.union_spec _)
  apply U.ex
  exact ((T.at 0).mem a.up.up).and ((T.at 1).mem (T.at 0))
theorem T.s (a : T f) : T fun M s => M.succ (f M s) := (a.pair (a.pair a)).su
theorem T.empty : T.{u} fun M _ => M.empty :=
  T.byMem (r:=fun _ _ _ => False) ⟨.bot,fun _ _ => Iff.rfl⟩
    (fun M _ _ => iff_of_false (M.empty_spec _) id)
theorem U.induct (h : T f) : U fun M s => M.inductiveSet (f M s) :=
  (T.empty.mem h).and (U.all (r:=fun M s x => M.mem x (f M s) → M.mem (M.succ x) (f M s))
    (((T.at 0).mem h.up).imp ((T.at 0).s.mem h.up)))
theorem U.sub (h : T f) (k : T g) : U fun M s => M.sub (f M s) (g M s) :=
  U.all (r:=fun M s x => M.mem x (f M s) → M.mem x (g M s))
    (((T.at 0).mem h.up).imp ((T.at 0).mem k.up))
theorem T.omega : T.{u} fun M _ => M.omega := by
  apply T.spec (r:=fun M _ x => M.inductiveSet x ∧ ∀ y, M.inductiveSet y → M.sub x y)
  · apply U.and (U.induct (T.at 0))
    apply U.all
    exact (U.induct (T.at 0)).imp (U.sub (T.at 1) (T.at 0))
  · intro M s a
    exact ⟨fun h => M.ext _ _ fun x =>
      ⟨h.2 _ M.infinity.1 x,M.infinity.2 _ h.1 x⟩,by rintro rfl; exact M.infinity⟩
theorem T.read (h : T f) (k : T g) : T fun M s => IU823FO.read M (f M s) (g M s) :=
  T.pick (r:=fun M s z => M.atPair (f M s) (g M s) z) T.empty
    ((k.up.ord (T.at 0)).mem h.up)
theorem T.ite (h : U p) (a : T f) (b : T g) :
    T fun M s => if p M s then f M s else g M s :=
  ((h.up.and a).or (h.neg.up.and b)).change fun M s => by
    by_cases l : p M (tail s) <;> simp [l]

def B (i : ∀ M : Model.{u}, E M → N M) := T fun M s => (i M s).v
def R (x : ∀ M : Model.{u}, E M → Real M) := T fun M s => (x M s).v
theorem B.v (a : B i) : T fun M s => (i M s).v := a
theorem R.v (a : R x) : T fun M s => (x M s).v := a
theorem B.up (a : B i) : B fun M s => i M (tail s) := a.v.up
theorem R.up (a : R x) : R fun M s => x M (tail s) := a.v.up
theorem B.zero : B.{u} fun _ _ => 0 := T.empty
theorem B.s (a : B i) : B fun M s => S (i M s) := a.v.s
theorem B.one : B.{u} fun _ _ => 1 := B.zero.s
theorem B.eq (a : B i) (b : B j) : U fun M s => i M s = j M s :=
  (a.v.eq b.v).change fun _ _ => ⟨N.ext,congrArg N.v⟩
theorem B.lt (a : B i) (b : B j) : U fun M s => i M s < j M s := a.v.mem b.v
theorem B.le (a : B i) (b : B j) : U fun M s => i M s ≤ j M s := (a.eq b).or (a.lt b)
theorem B.norm (a : T f) : B fun M s => asN M (f M s) := by
  have h := T.ite (a.mem T.omega) a T.empty
  apply U.change h
  intro M s
  by_cases e : M.mem (f M (tail s)) M.omega <;> simp [asN,e] <;> rfl
theorem B.val (a : T f) (b : B i) : B fun M s => IU823FO.val M (f M s) (i M s) :=
  B.norm (a.read b.v)

theorem view_mem (M : Model.{u}) (z x : M.obj) :
    M.mem x (view M z).v ↔ M.mem x M.omega ∧ M.mem x z := by
  have h : Inside (M:=M) (fun i => if M.mem i.v z then 1 else 0) :=
    graph_exists (Num.cond ((Num.norm (V.root M)).v.mem (V.const z)) (Num.const _) (Num.const _))
  by_cases p : M.mem x M.omega
  · let n : N M := ⟨x,p⟩
    have e := h.spec.2 n
    change M.mem x (view M z).v ↔ (if M.mem x z then (1:N M) else 0) ≠ 0 at e
    by_cases l : M.mem x z <;> simpa [l,p,nz] using e
  exact iff_of_false (fun r => p ((view M z).sub _ r)) (fun r => p r.1)
theorem R.view (a : T f) : R fun M s => IU823FO.view M (f M s) :=
  T.byMem (r:=fun M s z => M.mem z M.omega ∧ M.mem z (f M s))
    (((T.at 0).mem T.omega).and ((T.at 0).mem a.up)) (fun M _ => view_mem M _)
end IU821FO.Uniform
