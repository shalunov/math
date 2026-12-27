import IU8101PEquivalent
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ ν E Z I : M.obj}

def window (M : Model.{u}) (X Z I : M.obj) (n k : N M) :=
  Chart.part M (Part M X I) fun x =>
    ∀ i : N M, i < k → n ≤ i → M.mem (read M x i.v) (read M Z i.v)

theorem window_spec (X Z I : M.obj) (n k : N M) (x : M.obj) :
    M.mem x (window M X Z I n k) ↔ M.mem x (Part M X I) ∧
      ∀ i : N M, i < k → n ≤ i → M.mem (read M x i.v) (read M Z i.v) := by
  apply Chart.part_spec
  apply D.allN
  let i := Num.norm (V.last (base M))
  exact (i.lt (Num.const k)).imp (((Num.const n).le i).imp
    (((V.root M).up.rd i.v).mem ((V.const Z).rd i.v)))

theorem vWindow (X Z I : M.obj) {n k : Γ → N M} (a : Num A n) (b : Num A k) :
    V A (fun t => window M X Z I (n t) (k t)) := by
  apply vPart (V.const _)
  apply D.allN
  let i := Num.norm (V.last A.up.up)
  exact (i.lt b.up.up.up).imp ((a.up.up.up.le i).imp
    (((V.last _).up.rd i.v).mem ((V.const Z).rd i.v)))

theorem window_event (p : Codes M X Dm C R) (z : Trials M X Dm E μ Z)
    (n k : N M) (a : ∀ i : N M, i < k → M.mem i.v I) :
    Event (piChart M X Dm I) (window M X Z I n k) := by
  apply event_cut
  apply test_all
  · exact fun i v => (i.lt (Num.const _)).imp (((Num.const _).le i).imp
      ((v.rd i.v).mem ((V.const _).rd i.v)))
  intro i
  by_cases b : i < k
  · apply (test_const _ _).imp
    apply (test_const _ _).imp
    exact test_of_borel (((V.root M).rd (V.const _)).mem (V.const _))
      ((coordinate p i (a i b)).preimage (z.2 i).1.2)
  exact (test_const _ True).congr (fun _ => iff_of_true trivial (fun h => (b h).elim))

def onward (M : Model.{u}) (X Z : M.obj) (n : N M) :=
  Chart.part M (Part M X M.omega) fun x =>
    ∀ i : N M, n ≤ i → M.mem (read M x i.v) (read M Z i.v)

theorem vOnward (X Z : M.obj) {n : Γ → N M} (a : Num A n) :
    V A (fun t => onward M X Z (n t)) := by
  apply vPart (V.const _)
  apply D.allN
  let i := Num.norm (V.last A.up.up)
  exact (a.up.up.up.le i).imp (((V.last _).up.rd i.v).mem ((V.const _).rd i.v))

theorem onward_spec (X Z : M.obj) (n : N M) (x : M.obj) :
    M.mem x (onward M X Z n) ↔ M.mem x (Part M X M.omega) ∧
      ∀ i : N M, n ≤ i → M.mem (read M x i.v) (read M Z i.v) := by
  apply Chart.part_spec
  apply D.allN
  let i := Num.norm (V.last (base M))
  exact ((Num.const n).le i).imp (((V.root M).up.rd i.v).mem ((V.const _).rd i.v))

theorem onward_event (p : Codes M X Dm C R) (z : Trials M X Dm E μ Z) (n : N M) :
    Event (piChart M X Dm M.omega) (onward M X Z n) := by
  apply event_cut
  apply test_all
  · exact fun i v => ((Num.const _).le i).imp ((v.rd i.v).mem ((V.const _).rd i.v))
  intro i
  apply (test_const _ _).imp
  exact test_of_borel (((V.root M).rd (V.const _)).mem (V.const _))
    ((coordinate p i i.ok).preimage (z.2 i).1.2)

theorem window_decreases (X Z : M.obj) (n : N M) {i j : N M} (l : i ≤ j) :
    M.sub (window M X Z M.omega n j) (window M X Z M.omega n i) := by
  intro x hx
  obtain ⟨a,b⟩ := (window_spec _ _ _ _ _ _).mp hx
  exact (window_spec _ _ _ _ _ _).mpr ⟨a,fun k u => b k (tll u l)⟩

theorem window_limit (X Z : M.obj) (n : N M) (x : M.obj) :
    M.mem x (onward M X Z n) ↔ ∀ k : N M, M.mem x (window M X Z M.omega n k) := by
  rw [onward_spec]
  simp only [window_spec]
  exact ⟨fun h _ => ⟨h.1,fun i _ => h.2 i⟩,fun h => ⟨(h 0).1,fun i => (h (S i)).2 i (next i)⟩⟩

theorem window_inf (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (z : Trials M X Dm E μ Z) (n : N M)
    {B : M.obj} (b : M.mem B (NumberCuts M))
    (l : ∀ i : N M, M.sub B (read M ν (window M X Z M.omega n i))) :
    M.sub B (read M ν (onward M X Z n)) := by
  let G := tab M M.omega fun i => window M X Z M.omega n (asN M i)
  have f (i : N M) : read M G i.v = window M X Z M.omega n i := by
    unfold G
    rw [(tab_spec _ (vWindow X Z M.omega (Num.const n) (Num.norm (V.root M)))).2 _ i.ok,asN_v]
  apply (pi_limits (G:=G) ad p s (fun _ h => h) m (fun i => by
    rw [f];exact window_event p z _ _ (fun i _ => i.ok)) (onward_event p z n)).2 _ B b
  · intro i;rw [f];exact l i
  constructor
  · intro i j h
    rw [f,f]
    exact window_decreases _ _ _ h
  intro x
  simp only [f,window_limit]

end IU8101.FO.Probability
