import IU823Rules
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v w
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β}
variable {n m : α → ℕ}
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
set_option maxHeartbeats 140000
set_option maxRecDepth 2048

abbrev R (M : U) := {x : Tape // IU1082.real x ∈ M}

def deg (M : U) (r : Tape) : U :=
  ZFSet.range fun a : {x : Tape //
      IU1082.real x ∈ M ∧ actualDegree x = actualDegree r} =>
    IU1082.real a.val

theorem V.out {p : α → Tape} (hp : V A (fun x => IU1082.real (p x))) (c : Expr) :
    V A (fun x => IU823.out (p x) c) := by
  have i := (Num.last A).up (N Z)
  have j := Num.last (A.prod (N Z))
  induction c with
  | zero => simp_rw [out_zero]; apply V.rel; exact (Num.const 0).eq j
  | succ => simp_rw [out_succ]; apply V.rel; exact i.succ.eq j
  | left => simp_rw [out_left]; apply V.rel; exact i.left.eq j
  | right => simp_rw [out_right]; apply V.rel; exact i.right.eq j
  | oracle => simp_rw [out_oracle]; apply V.rel; exact (((hp.up _).up _).bit i).eq j
  | pair c d hc hd =>
    simp_rw [out_pair]; apply V.rel; exact D.stepPair ((hc.up _).up _) ((hd.up _).up _) i j
  | comp c d hc hd =>
    simp_rw [out_comp]; apply V.rel; exact D.stepComp ((hc.up _).up _) ((hd.up _).up _) i j
  | prim c d hc hd =>
    simp_rw [out_prim]; apply V.rel; exact D.stepPrim ((hc.up _).up _) ((hd.up _).up _) i j
  | mu c hc =>
    simp_rw [out_mu]; apply V.rel; exact D.stepMu ((hc.up _).up _) i j

variable (Z) (p : R M)
theorem stage_succ (n : ℕ) (r : U) :
    r ∈ (stage Z p (n+1)).val ↔ r ∈ (bank Z).set ∧ rule (M:=M) p.val (stage Z p n).val r :=
  (next_exists Z p (stage Z p n)).choose_spec r

theorem stage_mono {i j : ℕ} (h : i ≤ j) :
    (stage Z p i).val ⊆ (stage Z p j).val := by
  induction h with
  | refl => exact fun _ h => h
  | step h ih =>
    intro r hr
    exact (stage_succ Z p _ _).mpr ⟨(stage Z p _).property.2 (ih hr),.inl (ih hr)⟩

theorem stage_sound {n : ℕ} {r : U} (h : r ∈ (stage Z p n).val) :
    ∃ c, r = out p.val c := by
  induction n generalizing r with
  | zero => exact (ZFSet.notMem_empty _ h).elim
  | succ n ih =>
    rcases ((stage_succ Z p n r).mp h).2 with h|h|⟨f,g,hf,hg,h⟩
    · exact ih h
    · rcases h with h|h|h|h|h
      · exact ⟨.zero,h.trans (out_zero _).symm⟩
      · exact ⟨.succ,h.trans (out_succ _).symm⟩
      · exact ⟨.left,h.trans (out_left _).symm⟩
      · exact ⟨.right,h.trans (out_right _).symm⟩
      · exact ⟨.oracle,h.trans (out_oracle _).symm⟩
    · obtain ⟨c,hc⟩ := ih hf
      obtain ⟨d,hd⟩ := ih hg
      rw [hc,hd] at h
      rcases h with h|h|h|h
      · exact ⟨.pair c d,h.trans (out_pair _ _ _).symm⟩
      · exact ⟨.comp c d,h.trans (out_comp _ _ _).symm⟩
      · exact ⟨.prim c d,h.trans (out_prim _ _ _).symm⟩
      · exact ⟨.mu c,h.trans (out_mu _ _).symm⟩

theorem stage_complete (c : Expr) : ∃ n, out p.val c ∈ (stage Z p n).val := by
  have ob (u : Expr) : out p.val u ∈ (bank Z).set :=
    (grid Z).pow_mem.mpr ⟨((V.const (A:=N Z) p.property).out (p:=fun _ => p.val) u).memM 0,rel_sub _⟩
  have l (u : Expr) (h : leaf p.val (out p.val u)) :
      ∃ n, out p.val u ∈ (stage Z p n).val :=
    ⟨1,(stage_succ Z p 0 _).mpr ⟨ob _,.inr (.inl h)⟩⟩
  have k (u v w : Expr) (hu : ∃ n, out p.val u ∈ (stage Z p n).val)
      (hv : ∃ n, out p.val v ∈ (stage Z p n).val)
      (h : node (out p.val u) (out p.val v) (out p.val w)) :
      ∃ n, out p.val w ∈ (stage Z p n).val := by
    obtain ⟨i,hi⟩ := hu
    obtain ⟨j,hj⟩ := hv
    refine ⟨max i j+1,(stage_succ Z p _ _).mpr ⟨ob _,.inr (.inr ?_)⟩⟩
    exact ⟨⟨_,(grid Z).pow_mem.mp (ob u)⟩,⟨_,(grid Z).pow_mem.mp (ob v)⟩,
      stage_mono Z p (le_max_left i j) hi,stage_mono Z p (le_max_right i j) hj,h⟩
  induction c with
  | zero => exact l _ (.inl (out_zero _))
  | succ => exact l _ (.inr (.inl (out_succ _)))
  | left => exact l _ (.inr (.inr (.inl (out_left _))))
  | right => exact l _ (.inr (.inr (.inr (.inl (out_right _)))))
  | oracle => exact l _ (.inr (.inr (.inr (.inr (out_oracle _)))))
  | pair u v hu hv => exact k u v _ hu hv (.inl (out_pair _ _ _))
  | comp u v hu hv => exact k u v _ hu hv (.inr (.inl (out_comp _ _ _)))
  | prim u v hu hv => exact k u v _ hu hv (.inr (.inr (.inl (out_prim _ _ _))))
  | mu u hu => exact k u u _ hu hu (.inr (.inr (.inr (out_mu _ _))))

theorem Turing_stage (x : Tape) :
    ActualTuringLe x p.val ↔ ∃ n : ℕ, seqCode (bit x) ∈ (stage Z p n).val := by
  rw [show ActualTuringLe x p.val ↔ CompilesTape x p.val from
    (InvariantsUniversality.InvariantChoice.FiniteSlices.compilesTape_iff_actual_recursiveIn _ _).symm]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨n,hn⟩ := stage_complete Z p c
    have eq : seqCode (bit x) = out p.val c := by
      apply ZFSet.ext
      intro z
      by_cases hz : z ∈ ZFSet.prod om om
      · obtain ⟨a,ha,b,hb,rfl⟩ := ZFSet.mem_prod.mp hz
        obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
        obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hb
        change At (seqCode (bit x)) i j ↔ At (rel (Evaluates (bit p.val) c)) i j
        rw [at_seq]
        exact Iff.trans ⟨fun e => e ▸ (show Evaluates (bit p.val) c i (bit x i) from hc i),
          fun h => evaluates_unique (hc i) h⟩ at_rel.symm
      · exact iff_of_false (fun h => hz (seq_sub _ h)) (fun h => hz (rel_sub _ h))
    exact ⟨n,eq.symm ▸ hn⟩
  · rintro ⟨n,h⟩
    obtain ⟨c,e⟩ := stage_sound Z p h
    refine ⟨c,fun i => ?_⟩
    have ht : At (seqCode (bit x)) i (bit x i) := at_seq.mpr rfl
    rw [e] at ht
    exact at_rel.mp ht

variable {Z}
theorem D.turing {x : α → Tape} {p : α → R M}
    (hx : V A (fun a => IU1082.real (x a)))
    (hp : V A (fun a => IU1082.real (p a).val)) :
    D A (fun a => ActualTuringLe (x a) (p a).val) := by
  have h := V.seq (x:=fun a => bit (x a)) ((hx.up _).bit (Num.last A))
  apply (D.some (N Z) ((h.up _).mem (V.stage (p:=fun q : α × ℕ => p q.1)
    (hp.up _) (Num.last A)))).congr
  exact fun a => (Turing_stage Z (p a) (x a)).symm

theorem mem_deg {a r : Tape} (ha : IU1082.real a ∈ M) :
    IU1082.real a ∈ deg M r ↔ actualDegree a = actualDegree r := by
  rw [deg,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨b,_,hb⟩,h⟩
    exact (congrArg actualDegree (IU1082.real_injective h)).symm.trans hb
  · exact fun h => ⟨⟨a,ha,h⟩,rfl⟩

theorem V.degree {x : α → R M} (hx : V A (fun a => IU1082.real (x a).val)) :
    V A (fun a => deg M (x a).val) := by
  let E := Box.real Z
  apply V.subset E
  · intro a y hy
    obtain ⟨⟨b,hb,_⟩,rfl⟩ := ZFSet.mem_range.mp hy
    exact (E.spec _).mpr ⟨⟨b,hb⟩,rfl⟩
  have i := (D.turing (A:=A.prod E) (x:=fun a => a.2.val) (p:=fun a => x a.1)
    (V.snd A E) (hx.up E))
  have j := (D.turing (A:=A.prod E) (x:=fun a => (x a.1).val) (p:=fun a => a.2)
    (hx.up E) (V.snd A E))
  exact (i.and j).congr fun a => (actualDegree_eq_iff a.2.val (x a.1).val).symm.trans (mem_deg a.2.property).symm
end IU823
