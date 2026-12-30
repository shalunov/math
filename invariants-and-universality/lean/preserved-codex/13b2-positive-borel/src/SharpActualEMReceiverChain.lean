import SharpActualEMReceiverGround
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ i j U W : V.obj} {J : V.obj → Prop}

/-- Long blocks supply a point strictly above every prescribed ordinal.
Only a single entry of the block is needed. -/
theorem sharp_actual_em_receiver_cofinal (og : V.Ordinal γ) (blocks : longBlocks V J) :
    ∀ k, V.Ordinal k → ∃ j, J j ∧ V.mem k j := by
  intro k ok
  obtain ⟨f,_,_,atIndex,_⟩ := blocks (V.succ γ) k (sharp_em_succ_ordinal og) ok
  exact ⟨_,atIndex γ ((V.mem_succ _ _).mpr (.inr rfl))⟩

theorem sharp_actual_em_receiver_above_two
    (ord : ∀ i, J i → V.Ordinal i) (cofinal : ∀ k, V.Ordinal k → ∃ j, J j ∧ V.mem k j)
    {a b : V.obj} (oa : V.Ordinal a) (ob : V.Ordinal b) :
    ∃ j, J j ∧ V.mem a j ∧ V.mem b j := by
  rcases sharp_actual_em_receiver_compare oa ob with eq|ab|ba
  · subst b
    obtain ⟨j,h,aj⟩ := cofinal a oa
    exact ⟨j,h,aj,aj⟩
  · obtain ⟨j,h,bj⟩ := cofinal b ob
    exact ⟨j,h,(ord _ h).1 _ bj _ ab,bj⟩
  · obtain ⟨j,h,aj⟩ := cofinal a oa
    exact ⟨j,h,aj,(ord _ h).1 _ aj _ ba⟩

/-- Inclusion is obtained from the actual marked histories, even when
the two last levels were chosen independently. -/
theorem sharp_actual_em_receiver_inclusion (oi : V.Ordinal i) (oj : V.Ordinal j)
    (ij : V.mem i j) (left : relativeLast V (sharpMarkedDefBase V B) i U)
    (right : relativeLast V (sharpMarkedDefBase V B) j W) : V.sub U W := by
  obtain ⟨F,hf,fu⟩ := left
  obtain ⟨G,hg,gw⟩ := right
  have is := (V.mem_succ i i).mpr (.inr rfl)
  have js := (V.mem_succ j i).mpr (.inl ij)
  have levels := relative_history_coherent oi oj (fun X Y Z h k => by
    obtain ⟨_,_,one⟩ := sharp_marked_def_base_exists_unique V B X
    exact (one Y h).trans (one Z k).symm) hf hg i is js
  have stage := sharp_actual_em_history_stages oj hg j ((V.mem_succ j j).mpr (.inr rfl)) _ gw
  obtain ⟨_,_,rfl,mf,_⟩ := hf
  obtain ⟨_,_,rfl,mg,_⟩ := hg
  have eq : V.app G i = U := levels.symm.trans (map_at mf fu)
  exact stage.2.1 i U ij (eq ▸ (mg.2 _ js).2)

/-- Elementarity into the literal class follows from pairwise
elementarity and cofinality. The universal case moves the whole
assignment and an arbitrary class member into one later cut. -/
theorem sharp_actual_em_receiver_elementary
    (ord : ∀ i, J i → V.Ordinal i)
    (cofinal : ∀ k, V.Ordinal k → ∃ j, J j ∧ V.mem k j)
    (pairwise : ∀ i j U W, J i → J j → V.mem i j →
      relativeLast V (sharpMarkedDefBase V B) i U →
      relativeLast V (sharpMarkedDefBase V B) j W →
      ∀ s : Nat → V.obj, (∀ n, V.mem (s n) U) → ∀ φ : Formula,
        sharpClassSat V.mem (fun x => V.mem x U) s φ ↔
        sharpClassSat V.mem (fun x => V.mem x W) s φ)
    (hi : J i) (level : relativeLast V (sharpMarkedDefBase V B) i U) :
    classElementary V.mem (fun x => V.mem x U) (sharpLiteralConstructible V B) := by
  refine ⟨fun _ xu => ⟨i,U,ord _ hi,level,xu⟩,?_⟩
  intro s hs φ
  induction φ generalizing i U s with
  | eq _ _ | mem _ _ | bot => rfl
  | imp p q hp hq => exact imp_congr (hp hi level s hs) (hq hi level s hs)
  | all p ih =>
    constructor
    · rintro h x ⟨a,Y,oa,old,xy⟩
      obtain ⟨j,hj,ij,aj⟩ := sharp_actual_em_receiver_above_two ord cofinal (ord _ hi) oa
      have oj := ord _ hj
      obtain ⟨G,hg⟩ := sharp_actual_marked_history_base V B j oj
      have later : relativeLast V (sharpMarkedDefBase V B) j (V.app G j) := by
        refine ⟨G,hg,?_⟩
        obtain ⟨_,_,rfl,m,_⟩ := hg
        exact (m.2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2
      have sub := sharp_actual_em_receiver_inclusion (ord _ hi) oj ij level later
      have xg := sharp_actual_em_receiver_inclusion oa oj aj old later _ xy
      have h' := (pairwise _ _ _ _ hi hj ij level later s hs (.all p)).mp h
      have total (n : Nat) : V.mem (push x s n) (V.app G j) := by
        cases n with
        | zero => exact xg
        | succ n => exact sub _ (hs n)
      exact (ih hj later (push x s) total).mp (h' x xg)
    · intro h x xu
      have total (n : Nat) : V.mem (push x s n) U := by
        cases n with
        | zero => exact xu
        | succ n => exact hs n
      exact (ih hi level (push x s) total).mpr (h x ⟨i,U,ord _ hi,level,xu⟩)

/-- Single external finite tuple bound, with no internal coding assumption
on the tuple. This also handles a tuple of length zero. -/
theorem sharp_actual_em_receiver_tuple
    (ord : ∀ i, J i → V.Ordinal i)
    (cofinal : ∀ k, V.Ordinal k → ∃ j, J j ∧ V.mem k j)
    {n : Nat} (s : Fin n → V.obj) (os : ∀ a, V.Ordinal (s a)) (oi : V.Ordinal i) :
    ∃ j, J j ∧ V.mem i j ∧ ∀ a, V.mem (s a) j := by
  induction n generalizing i with
  | zero =>
    obtain ⟨j,hj,ij⟩ := cofinal i oi
    exact ⟨j,hj,ij,fun a => Fin.elim0 a⟩
  | succ n ih =>
    obtain ⟨k,hk,ik,rest⟩ := ih (fun a => s a.succ) (fun a => os a.succ) oi
    obtain ⟨j,hj,kj,sj⟩ := sharp_actual_em_receiver_above_two ord cofinal (ord _ hk) (os 0)
    have sub := (ord _ hj).1 _ kj
    refine ⟨j,hj,sub _ ik,?_⟩
    intro a
    exact Fin.cases sj (fun b => sub _ (rest b)) a

/-- The two finite tuples bound the entire support of all assignments
related by varies. Each fixed parameter is either the actual mark or
below i. Neither assignment has to belong to the model as an object. -/
theorem sharp_actual_em_receiver_support
    (ord : ∀ i, J i → V.Ordinal i)
    (cofinal : ∀ k, V.Ordinal k → ∃ j, J j ∧ V.mem k j)
    (hi : J i) {n : Nat} {s t : Fin n → V.obj}
    (ls : later V J i s) (lt : later V J i t) :
    ∃ j, J j ∧ V.mem i j ∧
      later V (fun k => J k ∧ V.mem k j) i s ∧
      later V (fun k => J k ∧ V.mem k j) i t ∧
      ∀ B W, V.mem B W → V.sub j W → ∀ x y,
        varies V i (fun z => z = B) s t x y → V.mem x W ∧ V.mem y W := by
  obtain ⟨k,hk,ik,sk⟩ := sharp_actual_em_receiver_tuple ord cofinal s
    (fun a => ord _ (ls.1 a).1) (ord _ hi)
  obtain ⟨j,hj,kj,tj⟩ := sharp_actual_em_receiver_tuple ord cofinal t
    (fun a => ord _ (lt.1 a).1) (ord _ hk)
  have oj := ord _ hj
  have ij := oj.1 _ kj _ ik
  have sj (a) := oj.1 _ kj _ (sk a)
  refine ⟨j,hj,ij,⟨fun a => ⟨⟨(ls.1 a).1,sj a⟩,(ls.1 a).2⟩,ls.2⟩,
    ⟨fun a => ⟨⟨(lt.1 a).1,tj a⟩,(lt.1 a).2⟩,lt.2⟩,?_⟩
  rintro B W bw jw x y (⟨rfl,h⟩|⟨a,rfl,rfl⟩)
  · have v : V.mem x W := h.elim (fun e => e.symm ▸ bw) (fun xi => jw _ (oj.1 _ ij _ xi))
    exact ⟨v,v⟩
  · exact ⟨jw _ (sj a),jw _ (tj a)⟩

/-- The literal ground receiver follows from ordinary elementarity
between marked levels and ordinary indiscernibility inside each cut.
There is no hypothesis about satisfaction in the full marked class. -/
theorem sharp_actual_em_receiver_chain
    (og : V.Ordinal γ) (bg : V.sub B γ)
    (ord : ∀ i, J i → V.Ordinal i) (above : ∀ i, J i → V.mem γ i)
    (blocks : longBlocks V J)
    (limits : ∀ i, J i → ¬∃ j, V.mem j i ∧ i = V.succ j)
    (pairwise : ∀ i j U W, J i → J j → V.mem i j →
      relativeLast V (sharpMarkedDefBase V B) i U →
      relativeLast V (sharpMarkedDefBase V B) j W →
      ∀ s : Nat → V.obj, (∀ n, V.mem (s n) U) → ∀ φ : Formula,
        sharpClassSat V.mem (fun x => V.mem x U) s φ ↔
        sharpClassSat V.mem (fun x => V.mem x W) s φ)
    (localGood : ∀ j W, J j → relativeLast V (sharpMarkedDefBase V B) j W →
      goodAt V (fun x => V.mem x W) (fun i => J i ∧ V.mem i j) (fun x => x = B)) :
    groundGood V B J := by
  have cofinal := sharp_actual_em_receiver_cofinal og blocks
  refine ⟨ord,blocks,?_,?_,limits⟩
  · intro i hi n s t ls lt u v variation φ
    obtain ⟨j,hj,ij,sj,tj,support⟩ := sharp_actual_em_receiver_support ord cofinal hi ls lt
    obtain ⟨W,lev,_,bw,jw,_⟩ := sharp_actual_em_history_level bg (ord _ hj) (above _ hj)
    have elem := sharp_actual_em_receiver_elementary ord cofinal pairwise hj lev
    have both (a) := support B W bw jw _ _ (variation a)
    have small := localGood j W hj lev i ⟨hi,ij⟩ n s t sj tj u v variation φ
    exact (elem.2 u (fun a => (both a).1) φ).symm.trans
      (small.trans (elem.2 v (fun a => (both a).2) φ))
  · intro i hi _ _
    obtain ⟨U,lev,_⟩ := sharp_actual_em_history_level bg (ord _ hi) (above _ hi)
    exact ⟨U,lev,sharp_actual_em_receiver_elementary ord cofinal pairwise hi lev⟩

end IU13B2.Dyadic.InternalTree.Loom
