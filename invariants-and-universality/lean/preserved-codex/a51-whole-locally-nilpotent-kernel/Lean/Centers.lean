module

public import Board

/-!
Finite local lemma on maximal charts.

For a fixed first part, only the largest priority among the candidate
slots can be used in a maximal-center event. Set all the other summands
in the ordered assignment to zero. This leaves a single choice of symbol
on that part, made at the unique winning chart.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered.Board

open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    {D : Alphabet G} {A : Set X} {x y : X} {a q : ℕ} {P Q : Tile G X}
    {b : Board D A q P Q} {N : Names b.R X}

def slot (i : Fin q) := -(i.val : ℤ)

theorem slot_in (i : Fin q) : InRange q (slot i) := by unfold slot InRange; omega

structure Owner (b : Board D A q P Q) (N : Names b.R X) where
  key : X → Fin q
  borel : Fibers key
  high : ∀ x, ∀ i : Fin q, b.val N (slot i) x ≤ b.val N (slot (key x)) x

theorem owner (b : Board D A q P Q) (N : Names b.R X) (pos : 0 < q) :
    Nonempty (Owner b N) := by
  let _ : Nonempty (Fin q) := ⟨⟨0,pos⟩⟩
  let cmp (x : X) (j : Fin q) := ∀ i : Fin q, b.val N (slot i) x ≤ b.val N (slot j) x
  have hi (j : Fin q) : Fibers (fun x => b.val N (slot j) x) := b.fibers _ N
  have m (j) : Borel fun x => cmp x j :=
    borel_all fun i => by
      refine (((hi i).pair (hi j)).map (fun p => decide (p.1 ≤ p.2)) true).congr ?_
      intro x
      simp
  have ex (x) : ∃ j, cmp x j := by
    obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin q => b.val N (slot i) x) Finset.univ_nonempty
    exact ⟨j,fun i => h i (Finset.mem_univ _)⟩
  obtain ⟨f,h,u,_⟩ := chooseCode m ex
  exact ⟨f,h,u⟩

theorem Owner.same (o : Owner b N) (hx : x ∈ A) (s : b.SameList x y) : o.key x = o.key y := by
  have key (j : Fin q) : b.val N (slot j) x = b.val N (slot j) y := by
    unfold val
    rw [s _ (slot_in _)]
  have h := b.unique N hx (slot_in (o.key x)) (slot_in (o.key y))
    (le_antisymm ((key _).le.trans ((o.high y _).trans (key _).ge)) (o.high x _))
  unfold slot at h
  exact Fin.ext (by omega)

variable (p : b.Peak N) (o : Owner b N)

theorem Owner.wins (hx : x ∈ A) (m : p.atCenter x)
    (i : Fin q) (g : G) (w : Word D (2*q) i.val g) (hy : g • x ∈ A) :
    o.key (g • x) = i ∧ b.chart (slot i) (g • x) = b.chart 0 x := by
  have tr (j : Fin q) := b.shift x hx g i.val w hy _ (slot_in j)
    (by unfold InRange slot; omega)
  have eq := tr i
  rw [slot,neg_add_cancel] at eq
  refine ⟨?_,eq⟩
  let j := o.key (g • x)
  have u : b.val N 0 x ≤ b.val N (slot j+i.val) x := by
    have a := o.high (g • x) i
    unfold val at *
    rw [tr i,tr j,slot,neg_add_cancel] at a
    exact a
  have v : InRange q (slot j+i.val) := by unfold InRange slot;omega
  have z := p.top x _ v
  rw [show (p.index x).val = 0 from m] at z
  have y := b.unique N hx v (show InRange q 0 by unfold InRange; omega) (le_antisymm z u)
  change j = i
  unfold slot at y
  exact Fin.ext (by omega)

def Hits (x : X) (s : ℕ → G) :=
  ∀ i : Fin q, Word D (2*q) i.val (s i.val) ∧ s i.val • x ∈ A

def Events (z : X) : Set (X × (ℕ → G)) :=
  {r | r.1 ∈ A ∧ b.chart 0 r.1 = z ∧ p.atCenter r.1 ∧
    r.2 ∈ profiles D (3*q) ∧ Hits (D := D) (A := A) (q := q) r.1 r.2}

theorem eventsFinite (t : Test D) (z : X) : (Events p z).Finite :=
  ((b.small (i := 0) (by unfold InRange;omega) z).prod
    (profiles_count t (3*q)).1).subset fun _ h => ⟨h.2.1,h.2.2.2.1⟩

variable (L : Names b.W X)

abbrev Vars (L : Names b.W X) := Fin L.size × Fin q

def key (s : X × (ℕ → G)) (i : Fin q) : Vars L :=
  (L.tag (P.cut (s.2 i.val • s.1)),i)

theorem eventChart {z : X} (r : Events p z) (i : Fin q) :
    b.chart (slot i) (r.val.2 i.val • r.val.1) = z := by
  obtain ⟨hx,hz,m,_,hits⟩ := r.property
  have e := b.shift _ hx _ _ (hits i).1 (hits i).2 _ (slot_in i)
    (by unfold InRange slot;omega)
  rw [slot,neg_add_cancel] at e
  exact e.trans hz

theorem common {z : X} (v : Vars L) (r s : Events p z)
    (h : ∃ i, key L r.val i = v) (k : ∃ i, key L s.val i = v) :
    P.cut (r.val.2 v.2.val • r.val.1) = P.cut (s.val.2 v.2.val • s.val.1) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  have f : i = v.2 := congrArg Prod.snd hi
  have g : j = v.2 := congrArg Prod.snd hj
  subst i j
  have a := b.named (slot_in v.2) (r.val.2 v.2.val • r.val.1)
  have d := b.named (slot_in v.2) (s.val.2 v.2.val • s.val.1)
  rw [eventChart p r] at a
  rw [eventChart p s] at d
  exact L.sep a d (congrArg Prod.fst (hi.trans hj.symm))

theorem load (t : Test D) (z : X) (v : Vars L) :
    {r : Events p z | ∃ i, key L r.val i = v}.ncard ≤
      P.size * (D.ncard+1)^(3*q) := by
  let U := {r : Events p z | ∃ i, key L r.val i = v}
  by_cases h : U.Nonempty
  · obtain ⟨s,hs⟩ := h
    let view (r : Events p z) := r.val.2 v.2.val • r.val.1
    let encode (r : Events p z) := (view r,r.val.2)
    have a := P.bound (P.cut (view s))
    have d := profiles_count t (3*q)
    have u : U.ncard ≤ ({x | P.cut x = P.cut (view s)} ×ˢ profiles D (3*q)).ncard := by
      refine ncard_le_ncard_of_injOn encode ?_ ?_ (a.1.prod d.1)
      · exact fun r hr => ⟨common p L v r s hr hs,r.property.2.2.2.1⟩
      intro r _ r' _ e
      obtain ⟨x,y⟩ := Prod.mk.inj e
      apply Subtype.ext
      refine Prod.ext ?_ y
      unfold view at x
      rw [y] at x
      exact MulAction.injective _ x
    rw [ncard_prod] at u
    exact u.trans (Nat.mul_le_mul a.2 d.2)
  change U.ncard ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,ncard_empty]
  exact Nat.zero_le _

def Satisfies (z : X) (f : Vars L → Fin a) :=
  ∀ r ∈ Events p z, ¬∃ c, ∀ i, f (key L r i) = c

theorem possible (t : Test D) (z : X) (size : 0 < a) (pos : 0 < q)
    (room : 4 * (q * (P.size * (D.ncard+1)^(3*q))) * a ≤ a^q) :
    ∃ f : Vars L → Fin a, Satisfies p L z f := by
  let _ : Finite (Events p z) := (eventsFinite p t z).to_subtype
  let _ : Nonempty (Fin a) := ⟨⟨0,size⟩⟩
  have u := avoidAgreement (fun r : Events p z => key L r.val)
    (fun _ _ _ e => congrArg Prod.snd e) (fun _ _ => (id : Fin a → Fin a))
    (fun _ _ => Function.injective_id) (load p L t z)
    (by rw [Nat.card_fin]; exact Nat.mul_pos pos (Nat.mul_pos P.pos (pow_pos (by omega) _)))
    (by simpa only [Nat.card_fin] using room)
  obtain ⟨f,h⟩ := u
  exact ⟨f,fun r hr => h ⟨r,hr⟩⟩

variable [Countable G] [StandardBorelSpace X]

theorem satBorel (ha : BorelAction G X) (ma : MeasurableSet A) (t : Test D)
    (f : Vars L → Fin a) : Borel fun z => Satisfies p L z f := by
  let S := profiles D (3*q)
  let _ : Finite S := (profiles_count t (3*q)).1.to_subtype
  let act (s : S) (i : Fin q) := s.val i.val
  let C (z : X) (g : G) (s : S) :=
    g • z ∈ A → b.chart 0 (g • z) = z → p.atCenter (g • z) →
    Hits (D := D) (A := A) (q := q) (g • z) s.val →
      ¬∃ c, ∀ i, f (key L (g • z,s.val) i) = c
  have mc (g : G) (s : S) : Borel fun z => C z g s := by
    have v (i : Fin q) : Measurable fun z => (act s i) • g • z := (ha _).comp (ha g)
    have h : Borel fun z => Hits (D := D) (A := A) (q := q) (g • z) s.val :=
      borel_all fun i => (borel_const _).and (v i ma)
    have tags (i : Fin q) : Fibers fun z => f (key L (g • z,s.val) i) :=
      (L.borel.comp (P.measurable.comp (v i))).map fun k => f (k,i)
    exact Borel.imp (ha g ma) ((borel_equal.pull ((b.meas _).comp (ha g)) measurable_id).imp
      ((p.atCenterBorel.comp (ha g)).imp
        (h.imp (borel_ex fun c => borel_all fun i => tags i c).not)))
  refine (borel_all fun g => borel_all (mc g)).congr ?_
  intro z
  constructor
  · rintro h ⟨x,s⟩ ⟨hx,r,u,a,d⟩
    change b.chart 0 x = z at r
    have v := b.near 0 (by unfold InRange; omega) x
    rw [r] at v
    obtain ⟨g,_,e⟩ := v.flip
    subst x
    exact h g ⟨s,a⟩ hx r u d
  intro h g s hx r u d
  exact h (g • z,s.val) ⟨hx,r,u,s.property,d⟩

theorem assign (ha : BorelAction G X) (ma : MeasurableSet A) (t : Test D)
    (size : 0 < a) (pos : 0 < q)
    (room : 4 * (q * (P.size * (D.ncard+1)^(3*q))) * a ≤ a^q) :
    ∃ u : X → Fin a, Fibers u ∧
      (∀ x ∈ A, ∀ y ∈ A, P.cut x = P.cut y → u x = u y) ∧
      ∀ c x, Fast D 1 (A ∩ {y | u y = c}) q 0 x → ¬p.atCenter x := by
  let _ : Nonempty (Fin a) := ⟨⟨0,size⟩⟩
  obtain ⟨o⟩ := owner b N pos
  obtain ⟨L⟩ := names ha b.Wfin
  obtain ⟨f,hf,check,_⟩ := chooseCode (satBorel p L (a := a) ha ma t)
    (fun z => possible p L t z size pos room)
  let g (i : Fin q) (x : X) :=
    f (b.chart (slot i) x) (L.tag (P.cut x),i)
  have mg (i) : Fibers (g i) :=
    ((hf.comp (b.meas (slot i))).pair (L.borel.comp P.measurable)).map
      (fun w => w.1 (w.2,i))
  let u (x : X) := g (o.key x) x
  have mu : Fibers u := fun j =>
    (borel_ex fun i => (o.borel i).and (mg i j)).congr fun _ => by simp [u]
  refine ⟨u,mu,?_,?_⟩
  · intro x hx y hy eq
    have s := b.part _ hx _ hy eq
    unfold u g
    rw [o.same hx s,s _ (slot_in _),eq]
  intro a x fast peak
  let B := A ∩ {y | u y = a}
  have hx := fast.start.1
  obtain ⟨s,m,v⟩ := fast.profile t
  rw [Nat.zero_add] at m
  have hits (i : Fin q) : Word D (2*q) i.val (s i.val) ∧ s i.val • x ∈ B := by
    obtain ⟨w,h⟩ := v i.val i.isLt.le
    rw [mul_one] at w
    exact ⟨w.longer t (by omega),h⟩
  have r : (x,s) ∈ Events p (b.chart 0 x) :=
    ⟨hx,rfl,peak,m,fun i => ⟨(hits i).1,(hits i).2.1⟩⟩
  refine check _ _ r ⟨a,fun i => ?_⟩
  obtain ⟨w,h⟩ := hits i
  obtain ⟨j,c⟩ := o.wins p hx peak i _ w h.1
  refine Eq.trans ?_ (show u (s i.val • x) = a from h.2)
  unfold u g
  rw [j,c]
  rfl

end Weiss.Ordered.Board
end
end
