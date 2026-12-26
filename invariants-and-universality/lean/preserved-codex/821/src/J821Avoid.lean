import J821Solovay
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

variable {R : M.obj} {B : Real M} {k : N M} {s q : Fn M}

theorem I_correct (hs : Inside s) (h : IWins R B k s) (a : Inside q) (b : Safe k q) :
    ¬ OpenAt B 0 (fstReal (runI s q)) ∧
    Rel R (fstReal (runI s q)) (sndReal (runI s q)) ∧
    ∀ i, ¬ Banned (q i) (fstReal (runI s q)) :=
  h _ _ (runI_in hs a) a (playsI hs a) b

def pad (t i : N M) := if i < lo t then look t i else 0
theorem pad_in (t : N M) : Inside (pad t) := by
  apply graph_exists; unfold pad; fw

def FiniteAvoidance (s : Fn M) (k : N M) :=
  ∀ t, (∀ i, i < lo t → Legal (look t i) (exponent k i)) →
    ∀ j, j < lo t → ¬ Banned (look t j) (fstReal (runI s (pad t)))

theorem finite_avoidance (hs : Inside s) (h : IWins R B k s) :
    FiniteAvoidance s k := by
  intro t e j l
  have b : Safe k (pad t) := by
    intro i
    rw [pad]
    split
    · exact e _ ‹_›
    · exact empty_legal _
  have u := (I_correct hs h (pad_in t) b).2.2 j
  rwa [pad,ite_eq_left l] at u

def Projection (s : Fn M) (k : N M) (a : Real M) :=
  ∃ q, Inside q ∧ Safe k q ∧ fstReal (runI s q) = a

theorem fst_agree {p r : Fn M} (h : Inside p) (l : Inside r)
    (n : N M) (e : Prefix p r n) : Agree (fstReal p) (fstReal r) n := by
  have a : Inside (fun i => lo (p i)) :=
    graph_exists ((FnV.fixed h).call (Num.norm (V.root M))).lo
  have b : Inside (fun i => lo (r i)) :=
    graph_exists ((FnV.fixed l).call (Num.norm (V.root M))).lo
  intro i d
  rw [fstReal,fstReal,a.bit_tape,b.bit_tape]
  exact congrArg (fun u => bool (lo u)) (e i d)

theorem pad_pre (a : Inside q) (n : N M) : Prefix q (pad (tab n q)) n := by
  intro i l
  rw [pad,lo_tab,ite_eq_left l,look_tab a l]

/-- An infinite sequence of legal internal bans cannot defeat an
I-strategy with the finite padded property. A failure at a cylinder
of length m has already occurred before round j + m + 1. -/
theorem finite_failure (hs : Inside s) (h : FiniteAvoidance s k)
    (a : Inside q) (e : Safe k q) (j : N M) :
    ¬ Banned (q j) (fstReal (runI s q)) := by
  rintro ⟨w,m,r⟩
  let n := S (plus j (lo w))
  let t := tab n q
  have l : j < n := llt (leP _ _) (next _)
  have d : lo w ≤ n := ll (leQ _ _) (.inr (next _))
  have u : lo t = n := lo_tab _ _
  have b : ∀ i, i < lo t → Legal (look t i) (exponent k i) := by
    intro i p
    rw [u] at p
    rw [look_tab a p]; exact e i
  have v := h t b j (u.symm ▸ l)
  rw [show look t j = q j from look_tab a l] at v
  refine v ⟨w,m,r.transfer (fst_agree (runI_in hs a) (runI_in hs (pad_in t)) _ ?_)⟩
  intro i hi
  exact I_causal hs a (pad_in t) (fun j lj => pad_pre a n j (trans lj (tll hi d)))

theorem no_batched_cover (hs : Inside s) (h : FiniteAvoidance s k)
    (a : Inside q) (e : Safe k q)
    (cover : ∀ x, Projection s k x → ∃ i, Banned (q i) x) : False := by
  obtain ⟨j,b⟩ := cover _ ⟨q,a,e,rfl⟩
  exact finite_failure hs h a e j b

def paired (a b : Real M) : Fn M := fun i => cp (bit a i) (bit b i)
theorem pairedD (a : RV A x) (b : RV A y) : FnV A (fun t => paired (x t) (y t)) :=
  let i := Num.norm (V.last A)
  (bitD a.up i).cp (bitD b.up i)
theorem paired_in (a b : Real M) : Inside (paired a b) :=
  (pairedD (A:=base M) (RV.const a) (RV.const b)).internal M.empty
theorem paired_eq (a b : Real M) :
    fstReal (paired a b) = a ∧ sndReal (paired a b) = b := by
  have h : Inside (fun i => lo (paired a b i)) :=
    graph_exists ((FnV.fixed (paired_in a b)).call (Num.norm (V.root M))).lo
  constructor
  · apply Real.by_bit
    intro i; rw [fstReal,h.bit_tape]; simp only [paired,lo_cp,bit_bool]
  · apply Real.by_bit
    intro i; rw [sndReal,witness,(paired_in a b).response.bit_tape]
    simp only [response,paired,hi_cp,bit_bool]

def danger (s : Fn M) (w : N M) :=
  ∃ n, ∃ a b : Real M, Mask (runII s (paired a b) n) w
theorem dangerD (h : Inside s) (a : Num A i) : D A (fun t => danger s (i t)) := by
  apply D.exN; apply D.exR; apply D.exR
  let n := (Num.norm (V.last A)).up.up
  let p := pairedD (RV.view (V.last A.up)).up (RV.view (V.last A.up.up))
  exact maskD ((runIID h p).call n) a.up.up.up

theorem danger_code (hs : Inside s) : ∃ U : Real M, ∀ j w, Mark U j w ↔ danger s w :=
  mark_set (fun _ w => danger s w) (dangerD hs (Num.norm (V.root _)).hi)

theorem II_legal (hs : Inside s) (h : IIWins R B k s) {p : Fn M} (hp : Inside p) :
    Safe k (runII s p) := by
  apply Classical.byContradiction; intro e
  exact h _ _ hp (runII_in hs hp) (playsII hs hp) (fun u => (e u).elim)

theorem II_cover (hs : Inside s) (h : IIWins R B k s) (t : Total M R)
    {U : Real M} (u : ∀ j w, Mark U j w ↔ danger s w) :
    ∀ a, ¬ OpenAt B 0 a → OpenAt U k a := by
  intro a d
  obtain ⟨b,e⟩ := t a
  have p := paired_in a b
  apply Classical.byContradiction; intro bad
  apply h _ _ p (runII_in hs p) (playsII hs p)
  intro _
  rw [(paired_eq a b).1,(paired_eq a b).2]
  exact ⟨d,e,fun i ⟨w,m,c⟩ => bad ⟨w,(u _ _).mpr ⟨i,a,b,m⟩,c⟩⟩

end IU821FO

