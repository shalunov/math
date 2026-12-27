import RN223Lower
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
variable {S₀ : M.obj}

def Family (M : Model.{u}) (I J H : M.obj) :=
  ∀ j, M.mem j J → OneOutput M I (read M H j)

def Supports (M : Model.{u}) (I J a H S₀ : M.obj) :=
  ArrayOf M J (read M S₀) S₀ ∧ ∀ j, M.mem j J → Reads M I (read M S₀ j) a (read M H j)

theorem canonical {f : M.obj → M.obj} (u : V (base M) f) :
    ArrayOf M J (read M (array M J f)) (array M J f) := by
  have h := array_spec (I:=J) u
  intro z
  rw [h z]
  exact ⟨fun ⟨i,hi,t⟩ => ⟨i,hi,by rw [array_read h hi,t]⟩,
    fun ⟨i,hi,t⟩ => ⟨i,hi,by rw [array_read h hi] at t; exact t⟩⟩

theorem support_graph (c : CountableIn M I)
    (s : ∀ j, M.mem j J → ∃ F, Reads M I F a (read M H j)) :
    ∃ S₀, Supports M I J a H S₀ := by
  let u := fun j => pick M.empty (fun F => Reads M I F a (read M H j))
  have d : V (base M) u := by
    apply V.pick (r:=fun j F => Reads M I F a (read M H j)) (V.const _)
    rn223
  refine ⟨_,canonical d,fun j hj => ?_⟩
  obtain ⟨F,t⟩ := s j hj
  rw [array_read (array_spec d) hj]
  unfold u
  rw [pick_spec (p:=fun F => Reads M I F a (read M H j)) t (fun _ w => unique_head c w t)]
  exact t

/-- Obtain the exact finite reader from the public §2.2.2 development.
No internal choice of the reader graphs across the family is required. -/
theorem from_222 (m : FairFacts M) (s : FiniteSlices M) (l : CaptureFor M I)
    (c : CountableIn M I) (f : Family M I J H) (a : M.obj) :
    ∃ S₀, Supports M I J a H S₀ := by
  apply support_graph c
  intro j hj
  obtain ⟨F,B,b,p⟩ := singleton_reader m s l c (f _ hj) a
  exact ⟨F,b,B,p⟩

def At (M : Model.{u}) (I J a H S₀ j r : M.obj) :=
  Exact M I (read M S₀ j) a r (Output M I a (read M H j) r) ∧
  Begin M I (read M S₀ j) a (read M H j) r ∧
  (∀ i, M.mem i I → Fresh M I a (read M H j) i r) ∧
  ∀ k, M.mem k J → ∀ F, Head M I F → ∀ i, M.mem i F → ¬ M.mem i (read M S₀ k) →
    Remove M I F i a (read M H j) (read M H k) r

def Good (M : Model.{u}) (I J a H S₀ r : M.obj) :=
  ∀ j, M.mem j J → At M I J a H S₀ j r

theorem d_remove {l f i b y w r : Γ → M.obj}
    (hl : V A l) (hf : V A f) (hi : V A i) (hb : V A b) (hy : V A y)
    (hw : V A w) (hr : V A r) :
    D A (fun t => Remove M (l t) (f t) (i t) (b t) (y t) (w t) (r t)) := by
  unfold Remove Output erase single
  rn223

syntax "rnf1" : tactic
macro_rules
 | `(tactic| rnf1) => `(tactic| first | with_reducible apply d_remove | rn1)
macro "rnf" : tactic => `(tactic| repeat' rnf1)

theorem at_one (ad : AD M) (sec : Sections M) (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (s : Supports M I J a H S₀) (hj : M.mem j J) :
    Typical M I (At M I J a H S₀ j) := by
  have b := s.2 _ hj
  apply typical_pair (read_exact b)
  apply typical_pair (start sec c (f _ hj) b)
  apply typical_pair
  · apply simultaneous_of_ad ad c c (fun i r => Fresh M I a (read M H j) i r)
    · unfold Fresh Known Positive X row Output
      rn223
    exact fun i hi => avoids sec c (f _ hj) hi a
  apply simultaneous_of_ad ad c q
  · rnf
  intro k hk
  have w := simultaneous_of_ad ad c (heads_countable c) (fun F r =>
    ∀ i, M.mem i F → ¬ M.mem i (read M S₀ k) →
      Remove M I F i a (read M H j) (read M H k) r) (by rnf)
  refine (w ?_).imp (fun r _ h F hf => h F ((head_spec _ _ _).mpr hf))
  intro F hF
  have v := (head_spec _ _ _).mp hF
  apply simultaneous_of_ad ad c (finite_countable v.2)
  · rnf
  intro i h
  by_cases u : M.mem i (read M S₀ k)
  · exact typical_all (fun _ _ no => (no u).elim)
  exact (remove_one ad sec c (f _ hk) (s.2 _ hk) v h u (read M H j)).imp
    (fun _ _ p _ => p)

theorem simultaneous (ad : AD M) (sec : Sections M)
    (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (s : Supports M I J a H S₀) :
    Typical M I (Good M I J a H S₀) := by
  apply simultaneous_of_ad ad c q (At M I J a H S₀)
  · unfold At Begin Fresh Known Positive Exact X row Output
    rnf
  exact fun _ hj => at_one ad sec c q f s hj

def Overlap (M : Model.{u}) (S₀ U : M.obj) :=
  ∃ i, ∀ j, M.mem j U → M.mem i (read M S₀ j)

def Lower (M : Model.{u}) (d e : M.obj) :=
  ∃ x : Real M, degree x = d ∧ Cone M x e

theorem lower_degree (x : Real M) (e : M.obj) : Lower M (degree x) e ↔ Cone M x e := by
  constructor
  · rintro ⟨z,h,y,t,p⟩
    exact ⟨y,t,((degree_eq _ _).mp h).2.trans p⟩
  · exact fun h => ⟨x,rfl,h⟩

def C (M : Model.{u}) (I a Y d : M.obj) :=
  Positive M I (fun t => Lower M d (Output M I a Y t))

theorem C_degree (x : Real M) :
    C M I a Y (degree x) ↔ Known M I a Y x := by
  unfold C Known
  simp only [lower_degree]

def Common (M : Model.{u}) (I a H U r : M.obj) :=
  ∃ d, (∃ x : Real M, d = degree x) ∧
    (∀ j, M.mem j U → Lower M d (Output M I a (read M H j) r)) ∧
    ¬ ∀ j, M.mem j U → C M I a (read M H j) d

/-- A single typical set answers every nonempty internal subfamily,
including every internally finite one. -/
theorem nerve_at (s : Supports M I J a H S₀) (g : Good M I J a H S₀ r)
    (sub : M.sub U J) (ne : ∃ j, M.mem j U) :
    Overlap M S₀ U ↔ Common M I a H U r := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨j,hj⟩ := ne
    have q := sub _ hj
    have hi := (s.2 _ q).1.1 i (h _ hj)
    refine ⟨_,⟨X M a r i,rfl⟩,fun k hk =>
      (lower_degree _ _).mpr (((g k (sub _ hk)).1 i).mp (h k hk)).2,?_⟩
    exact fun v => (g j q).2.2.1 i hi ((C_degree _).mp (v j hj))
  rintro ⟨_,⟨x,rfl⟩,below,ex⟩
  apply byContradiction
  intro dis
  apply ex
  intro j hj
  have p := g j (sub _ hj)
  apply (C_degree _).mpr
  apply eliminate (s.2 _ (sub _ hj)).1 (p.2.1 x ((lower_degree _ _).mp (below j hj)))
  intro F hf i hi l
  have bad : ∃ k, M.mem k U ∧ ¬ M.mem i (read M S₀ k) := by
    apply byContradiction
    intro n
    exact dis ⟨i,fun k hk => byContradiction (fun m => n ⟨k,hk,m⟩)⟩
  obtain ⟨k,hk,e⟩ := bad
  exact p.2.2.2 k (sub _ hk) F hf i hi e x ((lower_degree _ _).mp (below k hk)) l

theorem common_lower_criterion (ad : AD M) (sec : Sections M)
    (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (s : Supports M I J a H S₀) :
    Typical M I (fun r => ∀ U, Head M J U → (∃ j, M.mem j U) →
      (Overlap M S₀ U ↔ Common M I a H U r)) :=
  (simultaneous ad sec c q f s).imp fun _ _ h _ hu e => nerve_at s h hu.1 e

end IU223FO
