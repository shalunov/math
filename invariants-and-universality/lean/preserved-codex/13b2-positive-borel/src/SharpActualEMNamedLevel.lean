import SharpActualEMNameProbe
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ σ τ L M i j u t U X K P r : V.obj}
  {w : Nat → V.obj} {H : V.obj → Prop}

variable {k v Y : V.obj}

theorem sharp_actual_em_named_level (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (w 0)) (g : SharpEMGrammarAt V A w r) :
    ∃ φ : Formula, ∀ U i K x, SharpEMNameDomain V A w U →
      sharpClassSat V.mem (fun z => V.mem z U) w sharpEMCondensationProbe →
      V.Ordinal i → V.mem i U → relativeLast V (sharpMarkedDefBase V A) i K → V.mem x U →
      (sharpClassSat V.mem (fun z => V.mem z U) (push x (push i (V.env A))) φ ↔
        V.mem x K) := by
  obtain ⟨ψ,hψ⟩ := sharp_actual_em_level_formula V
  let names := sharp_actual_em_named_grammar p stock g
  let t := push (fun s : Nat → V.obj => s 0) (push (fun s => s 1) (fun i _ => w i))
  have ht (n : Nat) : sharpEMTermName V A w 2 (t n) := by
    rcases n with _|_|i
    · exact sharpEMTermName.slot V A w 2 0
    · exact sharpEMTermName.slot V A w 2 1
    · exact (names i).term _
  obtain ⟨φ,hφ⟩ := sharp_actual_em_substitute ψ 2 t ht
  refine ⟨φ,?_⟩
  intro U i K x d probe oi iu level xu
  let s := push x (push i (V.env A))
  have e : (fun n => t n s) = push x (push i w) := by
    funext n
    rcases n with _|_|n <;> rfl
  have hs (n) : V.mem (s n) U := by
    rcases n with _|_|n
    · exact xu
    · exact iu
    · exact d.mark
  exact (hφ _ d s hs rfl).trans (by
    rw [e]
    exact hψ _ _ _ _ _ _ _ g d.tr d.slots probe oi iu level xu)

/-- One level test over the original mark works at every realization
of this word, including those not known to be adherent. -/
theorem SharpEMRealizationTest.level_guard (q : SharpEMRealizationTest V A γ k v σ L Y H) :
    ∃ φ : Formula, ∀ i u U K, sharpEMRealizingLevel V A γ σ σ L L i u U →
      relativeLast V (sharpMarkedDefBase V A) i K →
      V.sub K U ∧ ∀ x, V.mem x U →
        (sharpClassSat V.mem (fun z => V.mem z U) (push x (push i (V.env A))) φ ↔
          V.mem x K) := by
  obtain ⟨w,P,r,p,stock,g,_⟩ := sharp_actual_em_limit_mount V A
  obtain ⟨φ,read⟩ := sharp_actual_em_named_level p stock g
  obtain ⟨_,_,_,_,_,ht,high⟩ := q.high
  refine ⟨φ,?_⟩
  intro i u U K low level
  obtain ⟨_,_,_,_,f⟩ := low.cut
  have iu := low.height.2.1
  have oi := ord_mem f.1.1 iu
  have sub := (sharp_actual_em_canonical_initial f.1.1 f.1.2 oi (.inr iu) level).1
  exact ⟨sub,fun x => read _ _ _ _ (low.name_domain p stock g)
    (low.probe high q.tail (.inr ht) p stock g) oi low.height.2.2.1 level⟩

end IU13B2.Dyadic.InternalTree.Loom
