import IU225Pairs
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

/-- The input coordinates whose degrees reduce to the indicated value. -/
def roots (A : ListCode M) (a t : M.obj) := collect M (fun x =>
  A.Pos x ∧ ∃ r : Real M, get a x = degree r ∧ Under r t)

theorem roots_spec (A : ListCode M) (a t : M.obj) (x : N M) :
    Has (roots A a t) x ↔ A.Pos x ∧ ∃ r : Real M, get a x = degree r ∧ Under r t :=
  collect_spec (P:=fun x => A.Pos x ∧ ∃ r : Real M, get a x = degree r ∧ Under r t)
    (by unfold Under; wfo) x
theorem rootsV {Γ : Type u} {C : Ctx M Γ} (A : ListCode M) {r t : Γ → M.obj}
    (u : V C r) (v : V C t) : V C (fun z => roots A (r z) (t z)) := by
  unfold roots collect; apply V.pick (V.const _); unfold Under; wfo
theorem roots_sub (A : ListCode M) (a t : M.obj) :
    M.sub (roots A a t) M.omega := by
  let P := fun x => A.Pos x ∧ ∃ r : Real M, get a x = degree r ∧ Under r t
  obtain ⟨s,h⟩ := sep (M:=M) M.omega (p:=fun z => P (asN M z)) (by unfold P Under; wfo)
  have e : roots A a t = s :=
    pick_spec (p:=fun s => ∀ z, M.mem z s ↔ M.mem z M.omega ∧ P (asN M z))
      h (fun r u => M.ext _ _ fun z => (u z).trans (h z).symm)
  rw [e]; exact fun z hz => ((h z).mp hz).1

def Value (M : Model.{u}) (R a t : M.obj) := M.mem (M.ordered a t) R
def FiniteOutput (A : ListCode M) (R : M.obj) :=
  ∀ a, Exact A a → Rows A a → ∃ (n : N M) (w : M.obj),
    (∀ i, i < n → ∃ r : Real M, get w i = degree r) ∧
    ∀ t, Value M R a t ↔ ∃ i, i < n ∧ t = get w i

/-- Single finite-set projection of the unordered support theorem.
S records the attained heads, Z the degrees in the empty-head part.
A finite family of finite subsets of internal omega has a common bound. -/
def SingleMap (M : Model.{u}) :=
  ∀ (A : ListCode M) (R : M.obj), FiniteOutput A R →
    ∃ (S Z : M.obj) (n : N M), (∀ s, M.mem s S → ∀ i, Has s i → i < n) ∧
      Full (fun r => ∀ a, Draw A r a →
        (∀ s, M.mem s S ↔ ∃ t, Value M R a t ∧ roots A a t = s) ∧
        (∀ t, M.mem t Z ↔ Value M R a t ∧ roots A a t = M.empty))

def Appears (B : ListCode M) (q : N M) (b t : M.obj) :=
  ∃ y, InRow B q y ∧ get b y = t

theorem agrees (e : Align B b c) (q : N M) (t : M.obj) :
    Appears B q b t ↔ Appears B q c t := by
  obtain ⟨g,u,v⟩ := e
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨_,⟨u.maps _ h.1,(u.same _ h.1).trans h.2⟩,(v _ h.1).symm⟩
  · rintro ⟨y,h,rfl⟩
    obtain ⟨i,hi,rfl⟩ := moveRow u h
    exact ⟨i,hi,v _ hi.1⟩

/-- Pull a single target block back to the ordered degree arrays. -/
theorem relation (f : Arrow A B F) (hq : Has B.dom q) :
    ∃ R, FiniteOutput A R ∧ ∀ a, Exact A a → Rows A a → ∀ b, Image A B F a b →
      ∀ t, Value M R a t ↔ Appears B q b t := by
  let P := fun z => ∃ a b t, z = M.ordered a t ∧ Image A B F a b ∧ Appears B q b t
  obtain ⟨R,k⟩ := sep (pairSpace M (arraySpace M) (M.power (M.power M.omega)))
    (p:=P) (by
      unfold P Image Appears InRow
      repeat' first | with_reducible apply rowsD | with_reducible apply orbitV | wstep)
  have e (a) (v : Exact A a) (u : Rows A a) (b) (w : Image A B F a b) (t) :
      Value M R a t ↔ Appears B q b t := by
    unfold Value; rw [k]
    constructor
    · rintro ⟨_,a',b',t',l,w',r⟩
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) l
      exact (agrees (align_of_eq w'.1 (w'.2.symm.trans w.2)) _ _).mp r
    · intro r
      refine ⟨pairMem (bounded v u) ?_,_,_,_,rfl,w,r⟩
      obtain ⟨y,hy,rfl⟩ := r
      obtain ⟨x,j⟩ := w.1 y hy.1
      rw [j]; apply (M.power_spec _ _).mpr
      intro z hz
      obtain ⟨s,rfl,_⟩ := (degree_spec x z).mp hz
      exact (M.power_spec _ _).mpr s.sub
  refine ⟨R,?_,e⟩
  intro a v u
  obtain ⟨b,w⟩ := f.typed a u
  obtain ⟨l,hl⟩ := seq_exists M (f:=fun i => get b (cp q i)) (by wfo)
  have eq (i) : get l i = get b (cp q i) := hl i
  refine ⟨B.len q,l,?_,?_⟩
  · intro i hi; rw [eq]; exact w.1 _ ((B.pos_pair _ _).mpr ⟨hq,hi⟩)
  intro t; rw [e _ v u b w]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨lt,r⟩ := rowIndex hy
    exact ⟨_,lt,by rw [eq,r]⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,⟨(B.pos_pair _ _).mpr ⟨hq,hi⟩,lo_cp _ _⟩,(eq _).symm⟩

end IU225.Necessity
