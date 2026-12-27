import D8111Emptiness

/-! Internal membership rankings for the coded counterplay search tree.
A partial recursion is evaluated on an internally downward-closed set.
No external recursion on a model's well-founded relations is used. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}


def RanksAt (r : Real M) (G : M.obj) (k : N M) :=
  ∀ y, M.mem y (read M G k.v) ↔ ∃ j, Search r k j ∧ y = read M G j.v
def PartRank (r : Real M) (G X : M.obj) :=
  ∀ k, readN X k → (∀ j, Search r k j → readN X j) ∧ RanksAt r G k
def At (r : Real M) (k : N M) (v : M.obj) :=
  ∃ G X : M.obj, PartRank r G X ∧ readN X k ∧ v = read M G k.v
def Known (r : Real M) (k : N M) := ∃ v, At r k v
def rankValue (r : Real M) (k : N M) := pick M.empty (At r k)

theorem ranksD (d : RV A x) (v : V A a) (u : Num A i) :
    D A (fun t => RanksAt (x t) (a t) (i t)) := by
  apply D.all
  apply D.iff ((V.last A).mem (v.up.rd u.up.v))
  apply D.exN
  let n := Num.norm (V.last A.up)
  exact (searchD d.up.up u.up.up n).and ((V.last A).up.eq (v.up.up.rd n.v))

theorem partRankD (d : RV A x) (v : V A a) (h : V A b) :
    D A (fun t => PartRank (x t) (a t) (b t)) := by
  apply D.allN
  let n := Num.norm (V.last A)
  apply D.imp (n.v.mem h.up)
  apply D.and _ (ranksD d.up v.up n)
  apply D.allN
  let m := Num.norm (V.last A.up)
  exact (searchD d.up.up n.up m).imp (m.v.mem h.up.up)

theorem atD (d : RV A x) (u : Num A i) (v : V A a) :
    D A (fun t => At (x t) (i t) (a t)) := by
  apply D.ex; apply D.ex
  let X := V.last A.up
  let G := (V.last A).up
  exact (partRankD d.up.up G X).and ((u.up.up.v.mem X).and (v.up.up.eq (G.rd u.up.up.v)))
theorem knownD (d : RV A x) (u : Num A i) : D A (fun t => Known (x t) (i t)) := by
  apply D.ex
  exact atD d.up u.up (V.last A)
theorem rankD (d : RV A x) (u : Num A i) : V A (fun t => rankValue (x t) (i t)) :=
  V.pick (r:=fun t => At (x t) (i t)) (V.const _) (atD d.up u.up (V.last A))

variable {r : Real M} {q : N M} {v : M.obj}
theorem rank_unique (o : InductiveOrder (Search r)) (g : At r q v) :
    rankValue r q = v := by
  apply pick_spec g
  rintro y ⟨H,Y,h,b,rfl⟩
  obtain ⟨G,X,d,a,rfl⟩ := g
  suffices ∀ i, readN Y i → readN X i → read M H i.v = read M G i.v from this _ b a
  intro i
  apply o.induct (P:=fun j => readN Y j → readN X j → read M H j.v = read M G j.v) _ _ i
  · unfold Internal readN; fd
  intro j ih s t
  apply M.ext
  intro z
  rw [(h j s).2,(d j t).2]
  exact exists_congr fun k => and_congr_right fun e => by
    rw [ih k e ((h j s).1 k e) ((d j t).1 k e)]

theorem known_eq (o : InductiveOrder (Search r)) (k : Known r q) :
    (∀ j, Search r q j → Known r j) ∧
    ∀ z, M.mem z (rankValue r q) ↔ ∃ j, Search r q j ∧ z = rankValue r j := by
  obtain ⟨_,G,X,g,h,rfl⟩ := k
  have step (j) (s : Search r q j) : At r j (read M G j.v) :=
    ⟨G,X,g,(g q h).1 j s,rfl⟩
  refine ⟨fun j s => ⟨_,step j s⟩,fun z => ?_⟩
  rw [rank_unique o (show At r q (read M G q.v) from ⟨G,X,g,h,rfl⟩),(g q h).2]
  exact exists_congr fun i => and_congr_right fun a => by rw [rank_unique o (step i a)]

theorem rank_image (r : Real M) (q : N M) :
    ∃ U, ∀ z, M.mem z U ↔ ∃ i, Search r q i ∧ z = rankValue r i := by
  let n := Num.norm (V.root M)
  obtain ⟨X,e⟩ := sep M.omega (searchD (RV.const r) (Num.const q) n)
  obtain ⟨Y,g⟩ := replace X (rankD (RV.const r) n)
  refine ⟨Y,fun z => (g _).trans ?_⟩
  constructor
  · rintro ⟨a,h,v⟩
    obtain ⟨t,p⟩ := (e a).mp h
    exact ⟨asN M a,p,v⟩
  rintro ⟨i,p,rfl⟩
  exact ⟨i.v,(e _).mpr ⟨i.ok,by rwa [asN_v]⟩,by rw [asN_v]⟩

theorem ranks_total (o : InductiveOrder (Search r)) (i : N M) : Known r i := by
  apply o.induct (P:=Known r) (knownD (RV.const r) (Num.norm (V.root M))) _ i
  intro q ih
  by_cases p : Known r q
  · exact p
  obtain ⟨U,u⟩ := rank_image r q
  let n := Num.norm (V.root M)
  let f := fun j => if j = q then U else rankValue r j
  obtain ⟨G,_,g⟩ := exact_seq (f:=f)
    (V.ite (n.eq (Num.const q)) (V.const U) (rankD (RV.const r) n))
  have e (j) (t : Known r j) : read M G j.v = rankValue r j :=
    (g j).trans (ite_eq_right (fun z : j = q => p (z ▸ t)))
  obtain ⟨X,b⟩ := internal_set (P:=fun j => j = q ∨ Known r j)
    ((n.eq (Num.const q)).or (knownD (RV.const r) n))
  refine ⟨read M G q.v,G,X,?_,(b q).mpr (.inl rfl),rfl⟩
  intro j v
  have step (k) (a : Search r j k) : Known r k := by
    rcases (b j).mp v with rfl|l
    · exact ih _ a
    exact (known_eq o l).1 _ a
  refine ⟨fun k a => (b k).mpr (.inr (step _ a)),fun z => ?_⟩
  have m : M.mem z (read M G j.v) ↔ ∃ k, Search r j k ∧ z = rankValue r k := by
    rcases (b j).mp v with h|l
    · subst j
      rw [g q]
      unfold f
      rw [ite_eq_left rfl,u]
    rw [e j l,(known_eq o l).2]
  exact m.trans (exists_congr fun k => and_congr_right fun a => by rw [e k (step k a)])

end IU8111DC
