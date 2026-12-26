import IU923Quant
import IU491Arithmetic

/-!
From the public arithmetic-matrix definition of a hyperarithmetic graph
to the two prefix projections of the real that codes its values.
-/

namespace IU923

open InvariantsUniversality.JPCube
open InvariantsUniversality.JPCube.Effective
open Encodable (encode)

/-- The natural variable is available at every position of the input. -/
def natTag {A : Type} (c : A → B) (p : A × ℕ) : B := pairB (c p.1) (fun _ => p.2)

namespace PR

/-- Wait for the queried entry before testing the pair consisting of
the first entry and the queried entry. -/
def readAt (i t : PR) : PR :=
  let j : PR := .comp i hd
  ifZero (.comp sub (.pair length j)) .zero
    (.comp t (.pair hd (.comp nth (.pair ident j))))

theorem run_readAt (i t : PR) (x : B) (n : ℕ) :
    run (readAt i t) (pre x n) = 0 ↔
      (run i (x 0) < n → run t (Nat.pair (x 0) (x (run i (x 0)))) = 0) := by
  cases n with
  | zero => simp [readAt]
  | succ n =>
    by_cases h : run i (x 0) < n+1
    · simp [readAt, run_hd_pre_succ, Nat.sub_eq_zero_iff_le, Nat.not_le.mpr h, h]
    · simp [readAt, run_hd_pre_succ, Nat.le_of_not_lt h, h]

end PR

variable {A : Type} {c d : A → B} {P R : A → Prop}

theorem proj.readAt (c : A → B) (i t : PR) :
    proj c (fun a => run t (Nat.pair (c a 0) (c a (run i (c a 0)))) = 0) := by
  refine ⟨.comp (.readAt i t) .fst, fun a => ?_⟩
  simp only [PR.run_comp, PR.run_fst, Nat.unpair_pair, PR.run_readAt]
  constructor
  · intro h
    exact ⟨fun _ => 0, fun _ _ => h⟩
  · rintro ⟨_, h⟩
    exact h _ (Nat.lt_succ_self _)

theorem proj.recode (h : proj c P) (f : PR) (hf : ∀ a i, run f (d a i) = c a i) :
    proj d P := by
  apply h.pull (.map f)
  intro a n
  rw [PR.run_map_pre, show run f ∘ d a = c a from funext (hf a)]

/-- Uniform access to the graph suffices to test the real for equality,
since every coordinate has exactly one correct value. -/
theorem hyp_of_graph_proj {f : B}
    (h : proj (fun n : ℕ => fun _ => n) (fun n => f n.unpair.1 = n.unpair.2)) : hyp f := by
  let c₁ := natTag (id : B → B)
  let c₂ := natTag c₁
  have hg : proj c₂ (fun p => f p.1.2 = p.2) := by
    have e : proj c₂ (fun p =>
        f (Nat.pair p.1.2 p.2).unpair.1 = (Nat.pair p.1.2 p.2).unpair.2) :=
      (h.comp (fun p : (B × ℕ) × ℕ => Nat.pair p.1.2 p.2)).recode
        (.pair (.comp .snd .fst) .snd) (by intros; simp [c₂, c₁, natTag, pairB])
    simpa only [Nat.unpair_pair] using e
  have hr : proj c₂ (fun p => p.1.1 p.1.2 = p.2) := by
    refine (proj.readAt c₂ (.comp .snd .fst)
      (.eqTest (.comp .fst (.comp .fst .snd)) (.comp .snd .fst))).congr (fun p => ?_)
    simp [c₂, c₁, natTag, pairB]
  have hc : proj c₁ (fun p => p.1 p.2 = f p.2) :=
    (hr.and hg).exists_nat.congr (by intro p; simp [eq_comm])
  exact hyp_of_proj_eq (hc.forall_nat.congr (fun w => funext_iff.symm))

theorem encode_option_bool (b : Option Bool) :
    encode b = (match b with | none => 0 | some x => 1 + x.toNat) := by
  cases b with
  | none => rfl
  | some x => cases x <;> rfl

theorem hyp_cq_of_graph_proj {q : Q}
    (h : proj (fun n : ℕ => fun _ => n) (graphTest (fun n => q n.unpair.1 n.unpair.2))) :
    hyp (cq q) := by
  apply hyp_of_graph_proj
  refine h.congr (fun n => ?_)
  simp only [graphTest, cq, encode_option_bool]
  cases q n.unpair.1.unpair.1 n.unpair.1.unpair.2 <;> rfl

namespace PR

theorem run_take (x : B) (n m : ℕ) (h : n ≤ m) :
    run (.tabulate .nth) (Nat.pair (pre x m) n) = pre x n := by
  rw [run_tabulate]
  exact pre_congr fun i hi => by simp [hi.trans_le h]

/-- The first witness entry chooses the disjunct. Run it on the
length-n prefix and witness tail at stage n+1, including n=0. -/
def eitherTest (s t : PR) : PR :=
  let m : PR := .comp length .snd
  let tag : PR := .comp hd .snd
  let args : PR := .pair (.comp (.tabulate .nth) (.pair .fst (.comp pred m))) (.comp tl .snd)
  ifZero m .zero (ifZero tag (.comp s args) (.comp t args))

theorem run_eitherTest_zero (s t : PR) (x w : B) :
    run (eitherTest s t) (Nat.pair (pre x 0) (pre w 0)) = 0 := by
  simp [eitherTest]

theorem run_eitherTest_succ (s t : PR) (x w : B) (n : ℕ) :
    run (eitherTest s t) (Nat.pair (pre x (n+1)) (pre w (n+1))) =
    run (if w 0 = 0 then s else t)
      (Nat.pair (pre x n) (pre (fun i => w (i+1)) n)) := by
  by_cases h : w 0 = 0 <;> simp [eitherTest, run_hd_pre_succ, run_tl_pre_succ,
    run_take _ _ _ (Nat.le_succ _), h]

def zipPrefix : PR := synchronized (.pair baseEntry sameEntry)

theorem run_zipPrefix (x y : B) (n : ℕ) :
    run zipPrefix (Nat.pair (pre x n) (pre y n)) = pre (pairB x y) n := by
  apply run_synchronized
  intro i hi
  simp [baseEntry, sameEntry, pairB, hi]

/-- Exact translation of the ordinary primitive recursion rules. -/
theorem of_natPrimrec {f : ℕ → ℕ} (h : Nat.Primrec f) : ∃ t : PR, run t = f := by
  induction h with
  | zero => exact ⟨.zero, funext run_zero⟩
  | succ => exact ⟨.succ, funext run_succ⟩
  | left => exact ⟨.fst, funext run_fst⟩
  | right => exact ⟨.snd, funext run_snd⟩
  | pair _ _ ih ig =>
    obtain ⟨s, rfl⟩ := ih
    obtain ⟨t, rfl⟩ := ig
    exact ⟨.pair s t, funext (run_pair s t)⟩
  | comp _ _ ih ig =>
    obtain ⟨s, rfl⟩ := ih
    obtain ⟨t, rfl⟩ := ig
    exact ⟨.comp s t, funext (run_comp s t)⟩
  | prec _ _ ih ig =>
    obtain ⟨s, rfl⟩ := ih
    obtain ⟨t, rfl⟩ := ig
    exact ⟨.recn s t, funext fun n => by rw [run]⟩

end PR

theorem proj.or (hP : proj c P) (hR : proj c R) : proj c (fun a => P a ∨ R a) := by
  obtain ⟨s, hs⟩ := hP
  obtain ⟨t, ht⟩ := hR
  refine ⟨.eitherTest s t, fun a => ?_⟩
  simp only [hs, ht]
  constructor
  · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · refine ⟨fun i => Nat.casesOn i 0 v, fun n => ?_⟩
      cases n with
      | zero => exact PR.run_eitherTest_zero _ _ _ _
      | succ n => rw [PR.run_eitherTest_succ]; exact hv n
    · refine ⟨fun i => Nat.casesOn i 1 v, fun n => ?_⟩
      cases n with
      | zero => exact PR.run_eitherTest_zero _ _ _ _
      | succ n => rw [PR.run_eitherTest_succ]; exact hv n
  · rintro ⟨w, hw⟩
    have e := fun n => (PR.run_eitherTest_succ s t (c a) w n).symm.trans (hw _)
    by_cases h : w 0 = 0
    · simp only [h, ite_true] at e
      exact Or.inl ⟨_, e⟩
    · simp only [h, ite_false] at e
      exact Or.inr ⟨_, e⟩

theorem proj.exists_real {P : B × A → Prop}
    (h : proj (fun p : B × A => pairB p.1 (c p.2)) P) : proj c (fun a => ∃ b, P (b, a)) := by
  obtain ⟨t, ht⟩ := h
  let args : PR := .pair (.comp .zipPrefix (.pair (.comp (.map .fst) .snd) .fst))
                         (.comp (.map .snd) .snd)
  refine ⟨.comp t args, fun a => ?_⟩
  simp only [args, PR.run_comp, PR.run_pair, PR.run_fst, PR.run_snd, Nat.unpair_pair,
    PR.run_map_pre, PR.run_zipPrefix]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨w, hw⟩ := (ht (b, a)).mp hb
    exact ⟨pairB b w, fun n => by rw [fst_pairB, snd_pairB]; exact hw n⟩
  · rintro ⟨v, hv⟩
    exact ⟨run .fst ∘ v, (ht (_, a)).mpr ⟨run .snd ∘ v, hv⟩⟩

theorem light.congr (h : light c P) (e : ∀ a, P a ↔ R a) : light c R :=
  ⟨h.1.congr e, h.2.congr (fun a => not_congr (e a))⟩

theorem light.neg (h : light c P) : light c (fun a => ¬P a) :=
  ⟨h.2, h.1.congr (fun _ => not_not.symm)⟩

theorem light.and (hp : light c P) (hr : light c R) : light c (fun a => P a ∧ R a) :=
  ⟨hp.1.and hr.1, (hp.2.or hr.2).congr (by intro; tauto)⟩

theorem light.comp_recode {D : Type} {d : D → B}
    (h : light c P) (k : D → A) (f : PR) (hf : ∀ a i, run f (d a i) = c (k a) i) :
    light d (fun a => P (k a)) :=
  ⟨(h.1.comp k).recode f hf, (h.2.comp k).recode f hf⟩

theorem light.readAt (c : A → B) (i t : PR) :
    light c (fun a => run t (Nat.pair (c a 0) (c a (run i (c a 0)))) = 0) :=
  ⟨proj.readAt c i t, (proj.readAt c i (.neTest t .zero)).congr (by intro; simp)⟩

theorem light.prim_test {p : ℕ → Prop} (hp : PrimrecPred p) (c : A → B) (i : PR) :
    light c (fun a => p (run i (c a 0))) := by
  classical
  obtain ⟨t, ht⟩ := PR.of_natPrimrec (Primrec.nat_iff.mp (Primrec.encode.comp hp.not.decide))
  refine (light.readAt c .zero (.comp t (.comp i .fst))).congr (fun a => ?_)
  simp only [PR.run_comp, PR.run_fst, Nat.unpair_pair, ht]
  by_cases h : p (run i (c a 0))
  · simp [h]
  · simp [h]

open Nat.Partrec (Code)

/-- Acceptance with a finite computation bound is an ordinary primitive
recursive predicate, so it supplies actual PR syntax for a prefix test. -/
theorem light.eval_mem (c : A → B) (i v : PR) (e : Code) :
    light c (fun a => run v (c a 0) ∈ e.eval (run i (c a 0))) := by
  let p := fun n : ℕ =>
    Code.evaln n.unpair.2 e n.unpair.1.unpair.1 = some n.unpair.1.unpair.2
  have hp : PrimrecPred p := by
    have l : Primrec (fun n : ℕ => n.unpair.1) := Primrec.fst.comp Primrec.unpair
    have r : Primrec (fun n : ℕ => n.unpair.2) := Primrec.snd.comp Primrec.unpair
    exact Primrec.eq.comp (Code.primrec_evaln.comp ((r.pair (Primrec.const e)).pair (l.comp l)))
      (Primrec.option_some.comp (r.comp l))
  let f : PR := .pair (.pair (.comp i .fst) (.comp v .fst)) .snd
  refine (light.prim_test hp (natTag c) f).exists_nat.congr (fun a => ?_)
  simp only [p, f, PR.run_pair, PR.run_comp, PR.run_snd, PR.run_fst, natTag, pairB,
    Nat.unpair_pair, Code.evaln_complete, Option.mem_def]

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem code_of_computable {f : α → β} (h : Computable f) :
    ∃ e : Code, ∀ a, e.eval (encode a) = Part.some (encode (f a)) := by
  obtain ⟨e, he⟩ := Code.exists_code.mp (Partrec.bind_decode₂_iff.mp h)
  refine ⟨e, fun a => ?_⟩
  rw [he]
  simp

theorem prim_valid (β : Type) [Primcodable β] :
    PrimrecPred (fun n => ∃ y : β, encode y = n) := by
  refine (Primrec.eq.comp (Primrec.option_isSome.comp (Primrec.decode₂ (α := β)))
    (Primrec.const true)).of_eq (fun n => ?_)
  simp only [Option.isSome_iff_exists, Encodable.decode₂_eq_some]

/-- Represent a real variable by the nonzero entries of an ordinary Baire real.
No ambient real parameters enter the prefix tests. -/
def bits (b : B) : RealVar := fun i => b i ≠ 0

theorem bits_surjective : Function.Surjective bits := by
  classical
  intro r
  refine ⟨fun i => if r i then 1 else 0, ?_⟩
  funext i
  apply propext
  by_cases h : r i <;> simp [bits, h]

/-- For a matrix with free first-order variable of type α, both truth values
have prefix projections uniformly on all valid codes. The extension to
other natural numbers is allowed to depend on the matrix. -/
def MatrixCode (p : RealVar → α → Prop) : Prop :=
  ∃ q : B × ℕ → Prop, light (natTag id) q ∧
    ∀ b x, q (b, encode x) ↔ p (bits b) x

namespace MatrixCode

variable {p r : RealVar → α → Prop}

theorem atom {P : α → Prop} (h : ComputablePred P) : MatrixCode (fun _ => P) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, he⟩ := code_of_computable hd
  refine ⟨_, light.eval_mem (natTag id) .snd (.const (encode true)) e, fun b x => ?_⟩
  simp only [natTag, pairB, PR.run_const, PR.run_snd, Nat.unpair_pair, he, Part.mem_some_iff,
    Encodable.encode_injective.eq_iff]
  rw [eq_comm, decide_eq_true_eq]

theorem read_nat : MatrixCode (fun r : RealVar => fun n : ℕ => r n) := by
  refine ⟨_, (light.readAt (natTag id) .snd (.comp .fst .snd)).neg, fun b n => ?_⟩
  simp [natTag, pairB, bits]

theorem neg (h : MatrixCode p) : MatrixCode (fun b x => ¬p b x) := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨_, hq.neg, fun b x => not_congr (e b x)⟩

theorem conj (hp : MatrixCode p) (hr : MatrixCode r) : MatrixCode (fun b x => p b x ∧ r b x) := by
  obtain ⟨q, hq, e⟩ := hp
  obtain ⟨u, hu, g⟩ := hr
  exact ⟨_, hq.and hu, fun b x => and_congr (e b x) (g b x)⟩

theorem ex {p : RealVar → α → β → Prop}
    (h : MatrixCode (fun b (z : α × β) => p b z.1 z.2)) :
    MatrixCode (fun b x => ∃ y, p b x y) := by
  obtain ⟨q, hq, e⟩ := h
  let c := natTag (natTag (id : B → B))
  have hv := light.prim_test (prim_valid β) c .snd
  have hx : light c (fun z => q (z.1.1, Nat.pair z.1.2 z.2)) :=
    hq.comp_recode (fun z : (B × ℕ) × ℕ => (z.1.1, Nat.pair z.1.2 z.2))
      (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd))
      (by intros; simp [c, natTag, pairB])
  refine ⟨_, (hv.and hx).exists_nat, fun b x => ?_⟩
  simp only [c, natTag, pairB, PR.run_snd, Nat.unpair_pair]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, hy⟩
    exact ⟨y, (e b (x, y)).mp hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨encode y, ⟨y, rfl⟩, (e b (x, y)).mpr hy⟩

theorem sub {p : RealVar → β → Prop} {f : α → β}
    (h : MatrixCode p) (hf : Computable f) : MatrixCode (fun b x => p b (f x)) := by
  obtain ⟨q, hq, e⟩ := h
  obtain ⟨u, hu⟩ := code_of_computable hf
  let c := natTag (natTag (id : B → B))
  have hv := light.eval_mem c (.comp .snd .fst) .snd u
  have hx : light c (fun z => q (z.1.1, z.2)) :=
    hq.comp_recode (fun z : (B × ℕ) × ℕ => (z.1.1, z.2))
      (.pair (.comp .fst .fst) .snd) (by intros; simp [c, natTag, pairB])
  refine ⟨_, (hv.and hx).exists_nat, fun b x => ?_⟩
  simp only [c, natTag, pairB, PR.run_comp, PR.run_snd, PR.run_fst, Nat.unpair_pair, hu,
    Part.mem_some_iff]
  simpa using e b (f x)

theorem of_ar (h : Ar p) : MatrixCode p := by
  induction h with
  | atom h => exact atom h
  | read h => exact read_nat.sub h
  | neg _ ih => exact ih.neg
  | conj _ _ ih ig => exact ih.conj ig
  | ex _ ih => exact ih.ex
  | sub _ h ih => exact ih.sub h

end MatrixCode

theorem proj_of_sigma11 {P : ℕ → Prop} (h : Sigma11 P) :
    proj (fun n : ℕ => fun _ => n) P := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨q, hq, g⟩ := MatrixCode.of_ar hp
  refine hq.1.exists_real.congr (fun n => ?_)
  rw [e]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨bits b, (g b n).mp hb⟩
  · rintro ⟨r, hr⟩
    obtain ⟨b, rfl⟩ := bits_surjective r
    exact ⟨b, (g b n).mpr hr⟩

theorem hyp_cq_of_hyperarithmetic {q : Q}
    (h : Hyperarithmetic (fun n => q n.unpair.1 n.unpair.2)) : hyp (cq q) :=
  hyp_cq_of_graph_proj (proj_of_sigma11 h.1)

end IU923
