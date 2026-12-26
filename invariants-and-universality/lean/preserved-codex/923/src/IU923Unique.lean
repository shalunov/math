import IU923UnaryCode

/-! A total closed witness graph for a lightface predicate. The public
complementary-tree separator supplies a computable well-founded code.
The witness stores a root bit and a value at every finite address.
Zero means false. A positive value is one plus the first successful
alternative. Requiring this least choice gives a unique witness while
keeping every local constraint closed. -/

open Set InvariantsUniversality InvariantsUniversality.JP491EffectiveSeparation
open InvariantsUniversality.JPCube.Effective

namespace IU923
namespace FullGraph

def index (a : Addr) := Encodable.encode a + 1

def yes (w : B) (a : Addr) : Prop := w (index a) ≠ 0

def hit (y : B) (u : List Bool) : Prop :=
  encodeB y ∈ JP491EffectiveSeparation.cyl u

/-- Unions offer their successful child indices. A complement or a
cylinder offers only index zero, and only when its test succeeds. -/
def offer (c : Code) (y : B) (P : Addr → Prop) (a : Addr) (i : ℕ) : Prop :=
  (c a = none ∧ P (a ++ [i])) ∨
  (c a = some none ∧ i = 0 ∧ ¬P (a ++ [0])) ∨
  (i = 0 ∧ ∃ u, c a = some (some u) ∧ hit y u)

def select (p : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ i, (p i → n ≠ 0 ∧ n ≤ i + 1) ∧ (n = i + 1 → p i)

def flag (n : ℕ) (P : Prop) : Prop := (n = 1 ∧ P) ∨ (n = 0 ∧ ¬P)

def graph (c : Code) (y w : B) : Prop :=
  flag (w 0) (yes w []) ∧ ∀ a, select (offer c y (yes w) a) (w (index a))

theorem select_exists (p : ℕ → Prop) : ∃ n, select p n := by
  classical
  by_cases h : ∃ i, p i
  · refine ⟨Nat.find h + 1, fun i => ⟨fun hi => ⟨Nat.succ_ne_zero _,
      Nat.succ_le_succ (Nat.find_min' h hi)⟩, ?_⟩⟩
    intro hi
    exact Nat.succ.inj hi ▸ Nat.find_spec h
  · exact ⟨0, fun i => ⟨fun hi => (h ⟨i, hi⟩).elim, fun hi => (Nat.succ_ne_zero i hi.symm).elim⟩⟩

theorem select_spec {p : ℕ → Prop} {n : ℕ} (hs : select p n) :
    n ≠ 0 ↔ ∃ i, p i := by
  refine ⟨fun hn => ?_, fun ⟨i, hi⟩ => ((hs i).1 hi).1⟩
  exact ⟨n-1, (hs _).2 (by omega)⟩

theorem select_unique {p : ℕ → Prop} {n m : ℕ} (hn : select p n) (hm : select p m) :
    n = m := by
  by_cases h : ∃ i, p i
  · have hn' := (select_spec hn).mpr h
    have hm' := (select_spec hm).mpr h
    have h₁ := ((hn (m-1)).1 ((hm _).2 (by omega))).2
    have h₂ := ((hm (n-1)).1 ((hn _).2 (by omega))).2
    omega
  · exact (not_ne_iff.mp (mt (select_spec hn).mp h)).trans
      (not_ne_iff.mp (mt (select_spec hm).mp h)).symm

variable {c : Code} {y w : B}

def actual (h : WellFounded (Child c)) (y : B) (a : Addr) :=
  encodeB y ∈ denote c h a

theorem offer_spec (h : WellFounded (Child c)) (a : Addr) (P : Addr → Prop)
    (ih : ∀ b, Child c b a → (P b ↔ actual h y b)) :
    (∃ i, offer c y P a i) ↔ actual h y a := by
  cases he : c a with
  | none =>
    have hi (i) : P (a ++ [i]) ↔ actual h y (a ++ [i]) :=
      ih _ ⟨i, rfl, Or.inl he⟩
    simp only [offer, he, hi, actual, denote_union c h a he, mem_iUnion]
    simp
  | some v =>
    cases v with
    | none =>
      have hi : P (a ++ [0]) ↔ actual h y (a ++ [0]) :=
        ih _ ⟨0, rfl, Or.inr ⟨he, rfl⟩⟩
      simp [offer, he, hi, actual, denote_compl c h a he]
    | some u =>
      simp [offer, he, actual, denote_cylinder c h a u he, hit, JP491EffectiveSeparation.cyl]

theorem graph_truth (h : WellFounded (Child c)) (hw : graph c y w) : yes w = actual h y := by
  funext a
  apply propext
  induction a using h.induction with
  | h a ih => exact (select_spec (hw.2 a)).trans (offer_spec h a _ ih)

theorem graph_exists (h : WellFounded (Child c)) (y : B) : ∃ w, graph c y w := by
  classical
  choose values hv using fun a => select_exists (offer c y (actual h y) a)
  let w : B := fun n => Nat.casesOn n (if actual h y [] then 1 else 0)
    (fun k => values (Denumerable.ofNat Addr k))
  have hw (a) : w (index a) = values a := by
    change values (Denumerable.ofNat Addr (Encodable.encode a)) = _
    rw [Denumerable.ofNat_encode]
  have ht : yes w = actual h y := by
    funext a
    apply propext
    rw [yes, hw]
    exact (select_spec (hv a)).trans (offer_spec h a _ fun _ _ => Iff.rfl)
  refine ⟨w, ?_⟩
  unfold graph
  rw [ht]
  refine ⟨?_, fun a => by rw [hw]; exact hv a⟩
  change flag (if actual h y [] then 1 else 0) (actual h y [])
  by_cases ha : actual h y [] <;> simp [flag, ha]

theorem graph_unique (h : WellFounded (Child c)) {v : B}
    (hw : graph c y w) (hv : graph c y v) : w = v := by
  have ht : yes w = yes v := (graph_truth h hw).trans (graph_truth h hv).symm
  unfold graph at hw hv
  rw [ht] at hw
  have haddr (a) : w (index a) = v (index a) := select_unique (hw.2 a) (hv.2 a)
  funext i
  cases i with
  | zero =>
    rcases hw.1 with ⟨h₁, hp⟩ | ⟨h₁, hp⟩ <;>
      rcases hv.1 with ⟨h₂, hq⟩ | ⟨h₂, hq⟩ <;> first | exact h₁.trans h₂.symm | contradiction
  | succ i => simpa only [index, Denumerable.encode_ofNat] using haddr (Denumerable.ofNat Addr i)

/-! Closedness of the local constraints. -/

private theorem clopen_read (n : ℕ) (P : ℕ → Prop) :
    IsClopen {p : B × B | P (p.2 n)} :=
  (isClopen_discrete {i | P i}).preimage
    ((continuous_apply (A := fun _ : ℕ => ℕ) n).comp continuous_snd)

private theorem clopen_hit (u : List Bool) : IsClopen {p : B × B | hit p.1 u} := by
  have ho : IsOpen (JP491EffectiveSeparation.cyl u) := PiNat.isOpen_cylinder _ _ _
  have hc : IsClosed (JP491EffectiveSeparation.cyl u) := by
    let f (i : ℕ) := u[i]?.getD false
    have he : JP491EffectiveSeparation.cyl u =
        ⋂ i : Fin u.length, {x : X | x i = f i} := by
      ext x
      rw [JP491EffectiveSeparation.cyl, PiNat.mem_cylinder_iff, mem_iInter]
      exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩
    rw [he]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const
  exact (show IsClopen (JP491EffectiveSeparation.cyl u) from ⟨hc, ho⟩).preimage
    (continuous_encodeB.comp continuous_fst)

private theorem clopen_offer (c : Code) (a : Addr) (i : ℕ) :
    IsClopen {p : B × B | offer c p.1 (yes p.2) a i} := by
  cases he : c a with
  | none =>
    simp only [offer, he, true_and, reduceCtorEq, false_and, exists_false, and_false, or_false]
    exact clopen_read _ (· ≠ 0)
  | some v =>
    cases v with
    | none =>
      by_cases hi : i = 0
      · simpa [offer, he, hi, yes] using clopen_read (index (a ++ [0])) (· = 0)
      · simp [offer, he, hi]
        exact ⟨isClosed_empty, isOpen_empty⟩
    | some u =>
      by_cases hi : i = 0
      · simpa [offer, he, hi] using clopen_hit u
      · simp [offer, he, hi]
        exact ⟨isClosed_empty, isOpen_empty⟩

private theorem clopen_imp {p q : B × B → Prop}
    (hp : IsClopen {x | p x}) (hq : IsClopen {x | q x}) :
    IsClopen {x | p x → q x} := by
  simp_rw [imp_iff_not_or, ofPred_or]
  exact hp.compl.union hq

theorem graph_closed (c : Code) : IsClosed {p : B × B | graph c p.1 p.2} := by
  unfold graph
  rw [ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ (isClosed_iInter fun a => ?_)
  · let F (z : ℕ × ℕ) := flag z.1 (z.2 ≠ 0)
    have hc : Continuous (fun p : B × B => (p.2 0, p.2 (index []))) :=
      ((continuous_apply _).comp continuous_snd).prodMk ((continuous_apply _).comp continuous_snd)
    exact (isClosed_discrete {z | F z}).preimage hc
  · unfold select
    rw [ofPred_forall]
    refine isClosed_iInter fun i => ?_
    rw [ofPred_and]
    exact ((clopen_imp (clopen_offer c a i) (clopen_read (index a) (fun n => n ≠ 0 ∧ n ≤ i+1))).inter
      (clopen_imp (clopen_read (index a) (· = i+1)) (clopen_offer c a i))).isClosed

/-! The same local conditions as an arithmetic matrix. -/

private theorem hit_iff (y : B) (u : List Bool) :
    hit y u ↔ (List.ofFn fun j : Fin u.length => Unary.digits (encodeB y) j) =
      u.map Bool.toNat := by
  rw [hit, JP491EffectiveSeparation.cyl, PiNat.mem_cylinder_iff]
  constructor
  · intro h
    refine List.ext_getElem (by simp) fun i _ hi => ?_
    have hi' : i < u.length := by simpa using hi
    rw [List.getElem_ofFn, List.getElem_map]
    exact congrArg Bool.toNat (by simpa [List.getElem?_eq_getElem hi'] using h i hi')
  · intro h i hi
    have he := congrArg (fun l : List ℕ => l[i]?) h
    simp only [List.getElem?_ofFn, List.getElem?_map, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq, Unary.digits] at he
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    have hinj : Function.Injective Bool.toNat := by decide
    exact hinj he

section Arithmetic

open Computable

variable {f g : RealVar → B}

theorem hit_ar (hf : Fn f) : Ar (fun r u => hit (f r) u) := by
  simp_rw [hit_iff]
  have hm : Primrec (fun u : List Bool => u.map Bool.toNat) :=
    Primrec.list_map Primrec.id ((Primrec.dom_bool Bool.toNat).comp Primrec.snd).to₂
  exact ((word_fn (Unary.digits_encodeB_fn hf)).sub list_length).eq (.lift hm.to_comp)

theorem read_fn (hg : Fn g) : Fn (fun r a => g r (index a)) :=
  hg.sub (succ.comp Computable.encode)

theorem yes_ar (hg : Fn g) : Ar (fun r a => yes (g r) a) :=
  ((read_fn hg).eq (.lift (const 0))).neg

theorem offer_ar (hc : Computable c) (hf : Fn f) (hg : Fn g) :
    Ar (fun r (p : Addr × ℕ) => offer c (f r) (yes (g r)) p.1 p.2) := by
  unfold offer
  apply Ar.disj
  · exact (Ar.eq (hc.comp fst) (const none)).conj
      ((yes_ar hg).sub (list_concat.comp fst snd))
  apply Ar.disj
  · exact (Ar.eq (hc.comp fst) (const (some none))).conj
      ((Ar.eq snd (const 0)).conj (((yes_ar hg).sub (list_concat.comp fst (const 0))).neg))
  apply Ar.conj (Ar.eq snd (const 0))
  apply Ar.ex
  exact (Ar.eq (hc.comp (fst.comp fst)) (option_some.comp (option_some.comp snd))).conj
    ((hit_ar hf).sub snd)

theorem select_ar (hc : Computable c) (hf : Fn f) (hg : Fn g) :
    Ar (fun r a => select (offer c (f r) (yes (g r)) a) (g r (index a))) := by
  unfold select
  apply Ar.all
  have hr : Fn (fun r (p : Addr × ℕ) => g r (index p.1)) := (read_fn hg).sub fst
  have hj : Fn (fun _ : RealVar => fun p : Addr × ℕ => p.2 + 1) :=
    .lift (succ.comp snd)
  have hle : Ar (fun r (p : Addr × ℕ) => g r (index p.1) ≤ p.2 + 1) :=
    (hr.pair hj).subst (Ar.le fst snd)
  have ho := offer_ar hc hf hg
  exact (ho.imp (((yes_ar hg).sub fst).conj hle)).conj ((hr.eq hj).imp ho)

theorem graph_ar (hc : Computable c) (hf : Fn f) (hg : Fn g) :
    Ar (fun r (_ : ℕ) => graph c (f r) (g r)) := by
  have hr : Fn (fun r (_ : ℕ) => g r 0) := hg.sub (const 0)
  have ht : Ar (fun r (_ : ℕ) => yes (g r) []) := (yes_ar hg).sub (const [])
  unfold graph flag
  apply Ar.conj
  · exact ((hr.eq (.lift (const 1))).conj ht).disj ((hr.eq (.lift (const 0))).conj ht.neg)
  apply Ar.all
  exact (select_ar hc hf hg).sub snd

end Arithmetic

theorem graph_proj (hc : Computable c) :
    proj (fun p : B × B => pairB p.1 p.2) (fun p => graph c p.1 p.2) := by
  have hf := (tape_fn 0).map (Primrec.nat_iff.mpr PR.fst.run_nat_primrec).to_comp
  have hg := (tape_fn 0).map (Primrec.nat_iff.mpr PR.snd.run_nat_primrec).to_comp
  have hp := proj_of_ar (graph_ar hc hf hg) (tape_fn 0)
  refine (hp.comp (fun p : B × B => pairB p.1 p.2)).congr fun p => ?_
  change (∃ r, graph c (run .fst ∘ tape 0 r) (run .snd ∘ tape 0 r) ∧
    tape 0 r = pairB p.1 p.2) ↔ graph c p.1 p.2
  constructor
  · rintro ⟨r, hr, he⟩
    rwa [he, fst_pairB, snd_pairB] at hr
  · intro hp'
    obtain ⟨r, hr⟩ := tape_surj (fun _ => pairB p.1 p.2)
    exact ⟨r, by rwa [hr, fst_pairB, snd_pairB], hr 0⟩

end FullGraph

open FullGraph

theorem unique_full_graph {A : Set B} (h : light id (fun y => y ∈ A)) :
    ∃ G : B → B → Prop, IsClosed {p : B × B | G p.1 p.2} ∧
      proj (fun p : B × B => pairB p.1 p.2) (fun p => G p.1 p.2) ∧
      (∀ y, ∃! w, G y w) ∧ ∀ y w, G y w → (y ∈ A ↔ w 0 = 1) := by
  obtain ⟨P, N, cp', cn, tp, tn, ep, en⟩ := (light_encodeB h).toJPCube
  obtain ⟨hc, hf, he⟩ := complementary_code P N cp' cn tp tn (by rw [ep, en])
  refine ⟨graph (separatorCode P N), graph_closed _, graph_proj hc, ?_, ?_⟩
  · intro y
    obtain ⟨w, hw⟩ := graph_exists hf y
    exact ⟨w, hw, fun _ hv => graph_unique hf hv hw⟩
  · intro y w hw
    have ht : yes w [] ↔ y ∈ A := by
      rw [graph_truth hf hw, actual, he, ep]
      exact isEmbedding_encodeB.injective.mem_set_image
    rw [← ht]
    rcases hw.1 with ⟨hw₀, hp⟩ | ⟨hw₀, hn⟩
    · exact iff_of_true hp hw₀
    · exact iff_of_false hn (by rw [hw₀]; decide)

end IU923
