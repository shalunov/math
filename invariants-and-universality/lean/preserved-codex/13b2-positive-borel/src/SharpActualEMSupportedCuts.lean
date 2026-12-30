import SharpActualEMRemarkable
import SharpActualEMElementaryCut
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {θ ℓ A γ D Q : V.obj}

/-- An actual increasing image of the common support, with elementary
cut transfer and full lower-parameter comparisons at each old label.
Here D is the given block and M is its mounting on the support B.
Both the diagram and the lifted block are sets in this same model. -/
theorem sharp_actual_em_supported_cuts
    (og : V.Ordinal γ) (ag : V.sub A γ) (ol : V.Ordinal ℓ)
    (ot : V.Ordinal θ) (large : ¬ V.AtMost θ V.omega)
    (dm : V.Map D θ Q) (ord : ∀ i, V.mem i θ → V.Ordinal (V.app D i))
    (high : ∀ i, V.mem i θ → V.mem γ (V.app D i))
    (inc : ∀ i j, V.mem i θ → V.mem j θ → V.mem i j → V.mem (V.app D i) (V.app D j)) :
    ∃ G : SharpEMDecoder V, ∃ Big Words Terms s,
      (∀ z, V.mem z Big ↔ (∃ i, V.mem i ℓ ∧ z = V.ordered V.empty i) ∨
        (∃ x, (V.mem x (V.succ γ) ∨ x = A) ∧ z = V.ordered (V.succ V.empty) x)) ∧
      (∀ w, V.mem w Words ↔ V.Map w V.omega Big) ∧
      V.Product G.C Words Terms ∧ V.Map s Terms (V.power ℓ) ∧
      (∀ c w i, V.mem c G.C → V.mem w Words →
        (V.mem i (V.app s (V.ordered c w)) ↔
          V.mem i ℓ ∧ ∃ n, V.mem n V.omega ∧ V.atPair w n (V.ordered V.empty i))) ∧
      ∀ f, V.Map f V.omega Terms →
        ∃ B b M U O T Theory N, V.sub B ℓ ∧ V.AtMost B V.omega ∧
          (∀ i, V.mem i B ↔ ∃ n, V.mem n V.omega ∧ V.mem i (V.app s (V.app f n))) ∧
          V.mem b θ ∧ V.Map M B (V.app D b) ∧
          (∀ i, V.mem i B → ∃ j, V.mem j b ∧ V.app M i = V.app D j) ∧
          (∀ i j, V.mem i B → V.mem j B → V.mem i j → V.mem (V.app M i) (V.app M j)) ∧
          relativeLast V (sharpMarkedDefBase V A) (V.app D b) U ∧
          sharpEMMinima V U O ∧ sharpEMFamily G U A O γ B M T Theory f ∧
          V.isTrans T ∧ V.mem A T ∧ V.mem γ T ∧ V.Map N B T ∧
          (∀ i, V.mem i B → V.Ordinal (V.app N i) ∧ V.mem γ (V.app N i)) ∧
          (∀ i j, V.mem i B → V.mem j B → V.mem i j → V.mem (V.app N i) (V.app N j)) ∧
          ∀ i, V.mem i B →
            (∀ K, relativeLast V (sharpMarkedDefBase V A) (V.app M i) K →
              (∀ v : Nat → V.obj, (∀ n, V.mem (v n) K) → ∀ p : Formula,
                sharpClassSat V.mem (fun x => V.mem x K) v p ↔
                sharpClassSat V.mem (fun x => V.mem x U) v p) →
              ∃ L, V.sub L T ∧ V.isTrans L ∧ V.mem A L ∧ V.mem γ L ∧
                (∀ x, V.Ordinal x → (V.mem x L ↔ V.mem x (V.app N i))) ∧
                ∀ v : Nat → V.obj, (∀ n, V.mem (v n) L) → ∀ p : Formula,
                  sharpClassSat V.mem (fun x => V.mem x L) v p ↔
                  sharpClassSat V.mem (fun x => V.mem x T) v p) ∧
            ∀ r t : Nat → V.obj, (∀ n, V.mem (r n) B) → (∀ n, V.mem (t n) B) →
              (∀ x, V.mem x (V.app M i) → ∀ p : Formula,
                sharpClassSat V.mem (fun z => V.mem z U) (push x (V.app M ∘ r)) p ↔
                sharpClassSat V.mem (fun z => V.mem z U) (push x (V.app M ∘ t)) p) →
              ∀ x, V.mem x (V.app N i) → ∀ p : Formula,
                sharpClassSat V.mem (fun z => V.mem z T) (push x (V.app N ∘ r)) p ↔
                sharpClassSat V.mem (fun z => V.mem z T) (push x (V.app N ∘ t)) p := by
  obtain ⟨G,Big,Words,Terms,s,big,words,terms,sm,_,read,families⟩ :=
    sharp_actual_em_marked_family og ag ol ot large dm ord high inc
  refine ⟨G,Big,Words,Terms,s,big,words,terms,sm,read,?_⟩
  intro f fm
  obtain ⟨B,b,M,sub,small,exactB,bt,mm,old,mi,U,level,_,_,_,_,⟨R,ties⟩,run⟩ := families f fm
  obtain ⟨F₀,hist,last⟩ := level
  obtain ⟨O,wo,_,prior⟩ := sharp_actual_em_initial_order (ord _ bt) hist last ties
  obtain ⟨T,Theory,tr,at',gt,family⟩ := run O wo
  obtain ⟨Fixed,Key,Local,Z,α,Stock,E,D₀,I,S,R₀,W,H,P,Plus,F,E',D',I',S',R',W',Y,J,
    mount,q,_⟩ := family.2
  have az := (mount.seed A).mpr (.inl ((mount.names _).mpr (.inr rfl)))
  have gz := (mount.seed γ).mpr (.inl ((mount.names _).mpr (.inl ((V.mem_succ _ _).mpr (.inr rfl)))))
  have mz : V.Map M B Z := ⟨mm.1,fun i ib => ⟨(mount.seed _).mpr (.inr ⟨i,ib,rfl⟩),(mm.2 _ ib).2⟩⟩
  have mh (i : V.obj) (ib : V.mem i B) := q.hull.seed _ (mz.2 i ib).1
  have mo (i : V.obj) (ib : V.mem i B) := ord_mem (ord _ bt) (mm.2 i ib).1
  have hi (i : V.obj) (ib : V.mem i B) : V.mem γ (V.app M i) := by
    obtain ⟨j,jb,e⟩ := old _ ib
    rw [e]
    exact high j (ot.1 _ bt _ jb)
  obtain ⟨N,nm,nr,ni⟩ := sharp_actual_em_descend_labels q mz gz mo hi mi
  refine ⟨B,b,M,U,O,T,Theory,N,sub,small,exactB,bt,mm,old,mi,⟨F₀,hist,last⟩,wo,family,
    tr,at',gt,nm,fun i ib => (nr i ib).2,ni,?_⟩
  intro i ib
  rw [(nr i ib).1]
  constructor
  · intro K levelK elem
    obtain ⟨ku,wk,pr⟩ := prior _ _ (mo i ib) (.inr (mm.2 i ib).1) levelK
    obtain ⟨L,lt,tl,al,gl,_,seg,_,ev⟩ := sharp_actual_em_elementary_cut q ku wk pr elem
      ag (hi i ib) (mo i ib) (mh i ib) az gz levelK
    exact ⟨L,lt,tl,al,gl,seg,ev⟩
  · intro r t rb tb good
    have eq (a : Nat → V.obj) (ab : ∀ n, V.mem (a n) B) :
        V.app N ∘ a = V.app F ∘ (V.app M ∘ a) := funext fun n => (nr _ (ab n)).1
    rw [eq r rb,eq t tb]
    exact sharp_actual_em_indiscernible_image q (mh _ ib)
      (fun n => mh _ (rb n)) (fun n => mh _ (tb n)) good

end IU13B2.Dyadic.InternalTree.Loom
