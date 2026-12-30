import SharpActualEMInitialOrders
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J K a : V.obj}

/-- A genuine witness in the intersection of an elementary initial level
and the hull. The large row and its restriction use the same code. -/
theorem sharp_actual_em_intersection_witness
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (sub : V.sub K U) (wo : sharpEMMinima V K O)
    (prior : ∀ x y, V.mem x K → V.mem y U → ¬ V.mem y K → V.atPair O x y)
    (elem : ∀ v : Nat → V.obj, (∀ n, V.mem (v n) K) → ∀ p : Formula,
      sharpClassSat V.mem (fun x => V.mem x K) v p ↔ sharpClassSat V.mem (fun x => V.mem x U) v p)
    (v : Nat → V.obj) (vh : ∀ n, V.mem (v n) H) (vk : ∀ n, V.mem (v n) K)
    (p : Formula) {x : V.obj} (xk : V.mem x K)
    (yes : sharpClassSat V.mem (fun z => V.mem z K) (push x v) p) :
    ∃ y, V.mem y H ∧ V.mem y K ∧ sharpClassSat V.mem (fun z => V.mem z K) (push y v) p := by
  obtain ⟨A₀,r⟩ := V.cut H (V.env K) (fun u => V.mem (u 0) (u 1)) (by int16410)
  change ∀ y, V.mem y A₀ ↔ V.mem y H ∧ V.mem y K at r
  obtain ⟨k,hk⟩ := sharp_actual_em_formula_slots V p
  obtain ⟨g,gm,read⟩ := sharp_actual_em_fill_slots k v (H := A₀)
    (fun n => (r _).mpr ⟨vh n,vk n⟩)
  have gmH := sharp_em_map_widen gm (show V.sub A₀ H from fun _ h => ((r _).mp h).1)
  have gmK := sharp_em_map_widen gm (show V.sub A₀ K from fun _ h => ((r _).mp h).2)
  obtain ⟨c,cert⟩ := sharp_actual_em_ordinary_coverage G p
  obtain ⟨E₀,D₀,I₀,S₀,R₀,W₀,left⟩ := sharp_actual_em_literal_rows G K A
  obtain ⟨B,L,small⟩ := sharp_actual_em_choice wo D₀ R₀
  have localRead (y : V.obj) (yk : V.mem y K) :
      V.atPair R₀ (V.ordered c g) y ↔ sharpClassSat V.mem (fun z => V.mem z K) (push y v) p := by
    refine (sharp_em_ordinary_terminal left cert gmK yk).trans (hk K _ _ ?_)
    intro n h
    cases n with
    | zero => rfl
    | succ n => exact read n (by omega)
  have cb := (small.dom _).mpr ⟨(left.nodes _).mpr ⟨_,_,sharp_actual_em_ordinary_valid cert,
    (left.env _).mpr gmK,rfl⟩,x,xk,(localRead _ xk).mpr yes⟩
  have agree := sharp_actual_em_initial_selector left q.old small q.hull.choice sub prior elem cert gmK
  have ip := agree.1.mp cb
  have yk := agree.2.2 ip
  have yh := q.hull.closed c g gmH ip
  have edge := (agree.2.1 _).mpr (q.hull.choice.map.2 _ ip).2
  exact ⟨_,yh,yk,(localRead _ yk).mp ((small.graph _ _).mp edge).2.2.1⟩

/-- The image of the earlier level intersected with the hull is an actual
transitive elementary substructure of T. Its ordinal part ends at F(a).
The earlier level itself need not have been placed in the seed. -/
theorem sharp_actual_em_elementary_cut
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J)
    (sub : V.sub K U) (wo : sharpEMMinima V K O)
    (prior : ∀ x y, V.mem x K → V.mem y U → ¬ V.mem y K → V.atPair O x y)
    (elem : ∀ v : Nat → V.obj, (∀ n, V.mem (v n) K) → ∀ p : Formula,
      sharpClassSat V.mem (fun x => V.mem x K) v p ↔ sharpClassSat V.mem (fun x => V.mem x U) v p)
    (ag : V.sub A γ) (ga : V.mem γ a) (oa : V.Ordinal a) (ah : V.mem a H)
    (az : V.mem A Z) (gz : V.mem γ Z)
    (level : relativeLast V (sharpMarkedDefBase V A) a K) :
    ∃ L, V.sub L T ∧ V.isTrans L ∧ V.mem A L ∧ V.mem γ L ∧
      (∀ x, V.mem x L ↔ ∃ y, V.mem y H ∧ V.mem y K ∧ V.app F y = x) ∧
      (∀ x, V.Ordinal x → (V.mem x L ↔ V.mem x (V.app F a))) ∧
      (∀ v : Nat → V.obj, (∀ n, V.mem (v n) H) → (∀ n, V.mem (v n) K) → ∀ p : Formula,
        sharpClassSat V.mem (fun x => V.mem x K) v p ↔
        sharpClassSat V.mem (fun x => V.mem x L) (V.app F ∘ v) p) ∧
      ∀ v : Nat → V.obj, (∀ n, V.mem (v n) L) → ∀ p : Formula,
        sharpClassSat V.mem (fun x => V.mem x L) v p ↔
        sharpClassSat V.mem (fun x => V.mem x T) v p := by
  obtain ⟨tr,ak,sk,seg⟩ := sharp_actual_em_history_mark ag oa ga level
  obtain ⟨L,r⟩ := V.cut T (push F (V.env K))
    (fun s => ∃ y, V.atPair (s 1) y (s 0) ∧ V.mem y (s 2)) (by int16410)
  change ∀ x, V.mem x L ↔ V.mem x T ∧ ∃ y, V.atPair F y x ∧ V.mem y K at r
  have lt : V.sub L T := fun _ h => ((r _).mp h).1
  have read (x : V.obj) : V.mem x L ↔ ∃ y, V.mem y H ∧ V.mem y K ∧ V.app F y = x := by
    constructor
    · intro xl
      obtain ⟨_,y,yx,yk⟩ := (r _).mp xl
      exact ⟨_,(pair_domain q.map yx).1,yk,map_at q.map yx⟩
    · rintro ⟨y,yh,yk,rfl⟩
      exact (r _).mpr ⟨(q.map.2 _ yh).1,y,(q.map.2 _ yh).2,yk⟩
  have trL : V.isTrans L := by
    intro x xl y yx
    obtain ⟨b,bh,bk,rfl⟩ := (read _).mp xl
    obtain ⟨c,ch,rfl⟩ := q.onto _ (q.trans _ (lt _ xl) _ yx)
    exact (read _).mpr ⟨c,ch,tr _ bk _ ((q.atomic _ _ ch bh).mp yx),rfl⟩
  have transfer (v : Nat → V.obj) (vh : ∀ n, V.mem (v n) H) (vk : ∀ n, V.mem (v n) K)
      (p : Formula) : sharpClassSat V.mem (fun x => V.mem x K) v p ↔
          sharpClassSat V.mem (fun x => V.mem x L) (V.app F ∘ v) p := by
    induction p generalizing v with
    | eq i j => exact ⟨congrArg (V.app F),q.inj _ _ (vh i) (vh j)⟩
    | mem i j => exact (q.atomic _ _ (vh i) (vh j)).symm
    | bot => exact Iff.rfl
    | imp p s hp hs => exact imp_congr (hp v vh vk) (hs v vh vk)
    | all p ih =>
      have next (x : V.obj) (xh : V.mem x H) (xk : V.mem x K) :
          sharpClassSat V.mem (fun x => V.mem x K) (push x v) p ↔
          sharpClassSat V.mem (fun x => V.mem x L) (push (V.app F x) (V.app F ∘ v)) p := by
        have e : V.app F ∘ push x v = push (V.app F x) (V.app F ∘ v) := by
          funext n
          cases n <;> rfl
        rw [← e]
        refine ih (push x v) ?_ ?_
        · intro n
          cases n with
          | zero => exact xh
          | succ n => exact vh n
        · intro n
          cases n with
          | zero => exact xk
          | succ n => exact vk n
      constructor
      · intro yes z zl
        obtain ⟨x,xh,xk,rfl⟩ := (read _).mp zl
        exact (next _ xh xk).mp (yes x xk)
      · intro yes z zk
        apply Classical.byContradiction
        intro no
        obtain ⟨y,yh,yk,fail⟩ := sharp_actual_em_intersection_witness q sub wo prior elem
          v vh vk (.imp p .bot) zk no
        exact fail ((next _ yh yk).mpr (yes _ ((read _).mpr ⟨y,yh,yk,rfl⟩)))
  refine ⟨L,lt,trL,(read _).mpr ⟨A,q.hull.seed _ az,ak,q.mark⟩,
    (read _).mpr ⟨γ,q.hull.seed _ gz,sk _ ga,q.bound⟩,read,?_,transfer,?_⟩
  · intro x ox
    constructor
    · intro xl
      obtain ⟨b,bh,bk,rfl⟩ := (read _).mp xl
      have ob : V.Ordinal b := by
        let v := fun _ : Nat => b
        have trf := transfer (push b v) (by intro n; cases n <;> exact bh) (by intro n; cases n <;> exact bk) sharpEMBoundedOrd
        have eq : V.app F ∘ push b v = push (V.app F b) (V.app F ∘ v) := by
          funext i
          cases i <;> rfl
        rw [eq] at trf
        exact (sharp_em_bounded_ord_truth tr bk v).mp (trf.mpr
          ((sharp_em_bounded_ord_truth trL xl _).mpr ox))
      exact (q.atomic _ _ bh ah).mpr ((seg _ ob).mp bk)
    · intro xa
      obtain ⟨b,bh,rfl⟩ := q.onto _ (q.trans _ (q.map.2 _ ah).1 _ xa)
      exact (read _).mpr ⟨b,bh,sk _ ((q.atomic _ _ bh ah).mp xa),rfl⟩
  · intro v vl p
    let u (n : Nat) := Classical.choose ((read _).mp (vl n))
    have row (n : Nat) : V.mem (u n) H ∧ V.mem (u n) K ∧ V.app F (u n) = v n :=
      Classical.choose_spec ((read _).mp (vl n))
    have uh (n : Nat) := (row n).1
    have uk (n : Nat) := (row n).2.1
    have vu : v = V.app F ∘ u := funext fun n => (row n).2.2.symm
    rw [vu]
    exact (transfer u uh uk p).symm.trans ((elem _ uk p).trans
      (sharp_actual_em_realized_theory q _ uh p))

end IU13B2.Dyadic.InternalTree.Loom
