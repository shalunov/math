import IU222InternalLaw

/-! All indices, arrays, finite subsets and events live in the membership
model. Positive means non-null for its dyadic budget at every internal scale. -/
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}

theorem witness (c : CountableIn M I) {P : M.obj → Prop}
    (h : Typical M I P) : ∃ t, Rows M I t ∧ P t := by
  apply byContradiction
  intro e
  exact full_product c (Null.subset h (fun t ht _ p => e ⟨t,ht,p⟩))

theorem tpPos (c : CountableIn M I) {P : M.obj → Prop}
    (h : Typical M I P) : Positive M I P := by
  intro n
  have k : Typical M I (fun t => ¬ P t) := n.subset (fun _ _ z => byContradiction z)
  obtain ⟨_,_,u,v⟩ := witness c (typical_pair h k)
  exact v u

theorem posImp {P Q : M.obj → Prop} (p : Positive M I P)
    (k : ∀ t, Rows M I t → P t → Q t) : Positive M I Q := fun h => p (h.subset k)

theorem pos_iff {P : M.obj → Prop} :
    Positive M I P ↔ ¬ Typical M I (fun t => ¬ P t) :=
  ⟨fun p h => p (Null.subset h (fun _ _ hp k => k hp)),
    fun p h => p (h.subset (fun _ _ z => byContradiction z))⟩

theorem lower_list (h : ∃ z : Real M, degree z = d) :
    ∃ g, Lists M g (fun x => Cone M x d) := by
  obtain ⟨g,f,u⟩ := lower_roster (single_fin M d) (single_degree h)
  exact ⟨g,f,fun x => by rw [← u]; simp only [Below,Cone,single_mem]⟩

/-- The whole countable lower cone is treated using the model's own
partial enumeration. The quantifier over naturals need not be standard. -/
theorem cone_all (ad : AD M) (c : CountableIn M I) (hd : ∃ z : Real M, degree z = d)
    (p : Real M → M.obj → Prop)
    (dp : ∀ g, D (base M).up (fun t => p (view M (read M g t.1)) t.2))
    (u : ∀ x, Cone M x d → Typical M I (p x)) :
    Typical M I (fun t => ∀ x, Cone M x d → p x t) := by
  obtain ⟨g,seq,e⟩ := lower_list hd
  let P := fun j t => Cone M (view M (read M g j)) d → p (view M (read M g j)) t
  have dk : D (base M).up (fun t => P t.1 t.2) := by
    apply D.imp (by fs222)
    exact dp g
  have v : ∀ j, M.mem j M.omega → Typical M I (P j) := by
    intro j _
    by_cases h : Cone M (view M (read M g j)) d
    · exact (u _ h).imp (fun _ _ k _ => k)
    · exact typical_all (fun _ _ z => (h z).elim)
  apply (simultaneous_of_ad ad c (countable_omega M) P dk v).imp
  intro t _ k x hx
  obtain ⟨n,hn⟩ := (e x).mp hx
  have y := k _ n.ok
  unfold P at y
  rw [seq_read seq n hn,view_eq] at y
  exact y hx

/-- A supplied singleton-output support, including the actual reader graph
on the retained subtuple. -/
def Reads (M : Model.{u}) (I F a Y : M.obj) :=
  Head M I F ∧ ∃ B, Typical M I (fun r =>
    Exact M I F a r (Output M I a Y r) ∧
    ∀ z, M.mem z (Output M F a B r) ↔ z = Output M I a Y r)

theorem read_exact (h : Reads M I F a Y) :
    Typical M I (fun r => Exact M I F a r (Output M I a Y r)) := by
  obtain ⟨_,_,k⟩ := h
  exact k.imp (fun _ _ v => v.1)

theorem unique_head (c : CountableIn M I) (h : Reads M I F a Y) (k : Reads M I G a Y) :
    F = G := by
  obtain ⟨_,_,p,q⟩ := witness c (typical_pair (read_exact h) (read_exact k))
  exact exact_unique p q

def May (M : Model.{u}) (I F a Y r : M.obj) (x : Real M) :=
  Positive M (diff M I F) (fun t => Cone M x (Output M I a Y (splice M I F r t)))

theorem d_may {l f b y s : Γ → M.obj} {x : Γ → Real M}
    (u : V A l) (v : V A f) (w : V A b) (k : V A y) (q : V A s) (h : RV A x) :
    D A (fun t => May M (l t) (f t) (b t) (y t) (s t) (x t)) := by
  unfold May Positive Output
  fl222
  exact h.up

theorem d_reads {l f b y : Γ → M.obj} (u : V A l) (v : V A f) (w : V A b) (k : V A y) :
    D A (fun t => Reads M (l t) (f t) (b t) (y t)) := by
  unfold Reads Exact Output X row
  fl222

syntax "rn1" : tactic
macro_rules
 | `(tactic| rn1) => `(tactic| first
   | with_reducible apply d_reads | with_reducible apply d_may
   | with_reducible apply D.allR | fb1)
macro "rn223" : tactic => `(tactic| repeat' rn1)

end IU223FO
