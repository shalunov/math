import IU631Roster
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

variable {κ B W a₀ c₀ d₀ : M.obj} {p : N M} {X Y Z : Real M}

def Twin (p : N M) (X Y : Real M) :=
  ∀ s, Used p s → Tail (col X s) (col Y s)

theorem tailChange {r s t v : Real M} (h : Tail r t) (g : Tail s v) :
    Tail r s ↔ Tail t v :=
  ⟨fun f => thenTail (revTail h) (thenTail f g),
   fun f => thenTail h (thenTail f (revTail g))⟩

theorem invariant (e : Twin p X Y) :
    Fiber M κ B W p a₀ c₀ d₀ Z X ↔ Fiber M κ B W p a₀ c₀ d₀ Z Y := by
  have u := e (fst p) (.inl rfl)
  have v := e (snd p) (.inr (.inl rfl))
  have w := e (thd p) (.inr (.inr rfl))
  have s : Split p X ↔ Split p Y := forall_congr' fun r =>
    forall_congr' fun h => not_congr (tailChange (e _ h.1) (e _ h.2))
  unfold Fiber Valid Diff input entry
  rw [s,tailChange u v,tailChange u w,tailChange v w,(clsEq _ _).mpr u,
    (clsEq _ _).mpr v,(clsEq _ _).mpr w]

theorem threeSlots {p i j l m : N M} (a : Used p i) (b : Used p j)
    (c : Used p l) (d : Used p m) :
    i = j ∨ l = m ∨ i = l ∨ i = m ∨ j = l ∨ j = m := by
  unfold Used at *
  grind

theorem oneDouble {i j : N M} (a : Doubled p i) (b : Doubled p j) : i = j := by
  have e := threeSlots a.1 a.2 b.1 b.2
  rcases e with h|h|h|h|h|h
  · exact (nz (cp_inj h).2.symm).elim
  · exact (nz (cp_inj h).2.symm).elim
  all_goals exact (cp_inj h).1

theorem distinctInRow {i j : N M} (hp : Chart p) (s : Split p X)
    (a : Used p i) (b : Used p j) (r : lo i = lo j) :
    Tail (col X i) (col X j) ↔ i = j := by
  refine ⟨?_,by rintro rfl; exact eqTail _⟩
  intro t
  obtain ⟨ei,hi⟩ := (hp.2.2 _ a).1
  obtain ⟨ej,hj⟩ := (hp.2.2 _ b).1
  rw [r] at ei
  rcases hi with h|h <;> rcases hj with k|k <;> rw [h] at ei <;> rw [k] at ej
  · exact ei.trans ej.symm
  · exact (s _ ⟨ei ▸ a,ej ▸ b⟩ (by rwa [← ei,← ej])).elim
  · exact (s _ ⟨ej ▸ b,ei ▸ a⟩ (revTail (by rwa [← ei,← ej]))).elim
  · exact ei.trans ej.symm

theorem diffIff {i j : N M} :
    Diff M a₀ c₀ (col X i) (col X j) ↔ entry M X i a₀ ≠ entry M X j c₀ := by
  unfold Diff entry
  constructor
  · intro e h
    obtain ⟨k,l⟩ := op_inj (M:=M) h
    exact e.elim (fun v => v l) (fun v => v ((clsEq _ _).mp k))
  · intro e
    by_cases k : a₀ = c₀
    · exact .inr fun t => e (by rw [(clsEq _ _).mpr t,k])
    · exact .inl k

theorem validIff :
    Valid M p a₀ c₀ d₀ X ↔ Split p X ∧
      entry M X (fst p) a₀ ≠ entry M X (snd p) c₀ ∧
      entry M X (fst p) a₀ ≠ entry M X (thd p) d₀ ∧
      entry M X (snd p) c₀ ≠ entry M X (thd p) d₀ := by
  unfold Valid
  rw [diffIff,diffIff,diffIff]

def bound (M : Model.{u}) (s t : M.obj) := M.power (M.power (M.sUnion (M.pair s t)))

theorem insidePair {s t u v : M.obj} (a : M.mem u s) (b : M.mem v t) :
    M.mem (M.ordered u v) (bound M s t) := by
  have left : M.mem u (M.sUnion (M.pair s t)) :=
    (M.union_spec _ _).mpr ⟨s,(M.pair_spec _ _ _).mpr (.inl rfl),a⟩
  have right : M.mem v (M.sUnion (M.pair s t)) :=
    (M.union_spec _ _).mpr ⟨t,(M.pair_spec _ _ _).mpr (.inr rfl),b⟩
  apply (M.power_spec _ _).mpr
  intro x hx
  apply (M.power_spec _ _).mpr
  intro y hy
  rcases (M.pair_spec _ _ _).mp hx with rfl|rfl
  · rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> exact left
  · rcases (M.pair_spec _ _ _).mp hy with rfl|rfl
    · exact left
    · exact right

def record (M : Model.{u}) (p : N M) (a c d : M.obj) (z x : Real M) :=
  M.ordered p.v (M.ordered a (M.ordered c (M.ordered d (M.ordered z.v x.v))))

def InRoster (M : Model.{u}) (κ B W t : M.obj) :=
  ∃ (p : N M) (a c d : M.obj) (z x : Real M),
    t = record M p a c d z x ∧ Fiber M κ B W p a c d z x

theorem rosterSet (M : Model.{u}) (κ B W : M.obj) :
    ∃ F, ∀ t, M.mem t F ↔ InRoster M κ B W t := by
  let R := M.power M.omega
  let Dm := bound M M.omega (bound M κ (bound M κ (bound M κ (bound M R R))))
  have di : D (base M) (InRoster M κ B W) := by
    unfold InRoster record
    repeat' first | with_reducible apply fiberD | roster1
  obtain ⟨F,h⟩ := sep Dm di
  refine ⟨F,fun t => (h t).trans ⟨And.right,fun u => ⟨?_,u⟩⟩⟩
  obtain ⟨p,a,c,d,z,x,rfl,⟨_,ha,hc,hd,_⟩,_⟩ := u
  exact insidePair p.ok (insidePair ha (insidePair hc (insidePair hd
    (insidePair ((M.power_spec _ _).mpr z.sub) ((M.power_spec _ _).mpr x.sub)))))

theorem recordIff : InRoster M κ B W (record M p a₀ c₀ d₀ Z X) ↔
    Fiber M κ B W p a₀ c₀ d₀ Z X := by
  constructor
  · rintro ⟨q,a,c,d,z,x,e,r⟩
    obtain ⟨j,e1⟩ := op_inj (M:=M) e
    obtain ⟨ea,e2⟩ := op_inj (M:=M) e1
    obtain ⟨ec,e3⟩ := op_inj (M:=M) e2
    obtain ⟨ed,e4⟩ := op_inj (M:=M) e3
    obtain ⟨l,k⟩ := op_inj (M:=M) e4
    rwa [N.ext j,ea,ec,ed,Real.ext l,Real.ext k]
  · exact fun e => ⟨_,_,_,_,_,_,rfl,e⟩
end IU631FO
