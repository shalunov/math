import SharpActualEMLimitSlots
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A U a H C P K L : V.obj} {v : Nat → V.obj}

/-- The rank of a rooted parser record is read in its own rank table. -/
def sharpEMPaddedRankRead (V : ZFCModel.{0}) (c n : V.obj) : Prop :=
  ∃ e k i g, g = V.ordered e k ∧ c = V.ordered g i ∧ V.atPair k i n

theorem sharp_actual_em_padded_rank_unique
    (r : V.Rel C V.omega L (sharpEMPaddedRankRead V))
    (s : V.Rel C V.omega K (sharpEMPaddedRankRead V)) : L = K := by
  apply V.laws.ext
  intro z
  constructor
  · intro h
    obtain ⟨c,n,cc,nw,rfl⟩ := r.1 _ h
    exact (s.2 _ _ cc nw).mpr ((r.2 _ _ cc nw).mp h)
  · intro h
    obtain ⟨c,n,cc,nw,rfl⟩ := s.1 _ h
    exact (r.2 _ _ cc nw).mpr ((s.2 _ _ cc nw).mp h)

/-- Recover the canonical rank directly from the parser ranks, without
any compatibility condition on the old witness K. -/
theorem sharp_actual_em_padded_rank (stock : sharpEMPaddedCodes V P (v 0))
    (G : SharpEMGrammarAt V A v K) :
    ∃ L, SharpEMGrammarAt V A v L ∧ V.Rel (v 0) V.omega L (sharpEMPaddedRankRead V) := by
  obtain ⟨L,r⟩ := V.relate (v 0) V.omega (V.env V.empty)
    (fun s => sharpEMPaddedRankRead V (s 0) (s 1))
    (by unfold sharpEMPaddedRankRead; int16410)
  change V.Rel (v 0) V.omega L (sharpEMPaddedRankRead V) at r
  have total (c : V.obj) (cc : V.mem c (v 0)) :
      ∃ n, V.mem n V.omega ∧ sharpEMPaddedRankRead V c n ∧
        ∀ m, V.mem m V.omega → sharpEMPaddedRankRead V c m → m = n := by
    obtain ⟨e,k,i,_,km,io,rfl,_⟩ := (stock _).mp cc
    refine ⟨_,(km.2 _ io).1,⟨e,k,i,_,rfl,rfl,(km.2 _ io).2⟩,?_⟩
    rintro m _ ⟨_,_,_,_,rfl,eq,h⟩
    obtain ⟨p,rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨_,rfl⟩ := ordered_inj (M := V) p
    exact (map_at km h).symm
  have lm := (r.map total).1
  have read {e k i : V.obj} (cc : V.mem (V.ordered (V.ordered e k) i) (v 0))
      (km : V.Map k V.omega V.omega) (io : V.mem i V.omega) :
      V.app L (V.ordered (V.ordered e k) i) = V.app k i :=
    map_at lm ((r.2 _ _ cc (km.2 _ io).1).mpr ⟨e,k,i,_,rfl,rfl,(km.2 _ io).2⟩)
  refine ⟨L,⟨G.omega,G.zero,G.marked,G.tail,G.codes,G.el,G.er,G.ml,G.mr,G.mk,
    G.fl,G.fr,G.body,lm,?_⟩,r⟩
  intro c d cc dc edge
  have lower {t : V.obj} (child : V.mem t (sharpChildrenTags V))
      (h : sharpChildRead V t c d) : V.mem (V.app L d) (V.app L c) := by
    obtain ⟨e,k,i,j,_,rfl,rfl,rfl,tag⟩ := h
    obtain ⟨_,_,_,_,km,io,eq,ranks,_⟩ := (stock _).mp cc
    obtain ⟨p,rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) p
    obtain ⟨_,_,_,_,_,jo,eq',_⟩ := (stock _).mp dc
    obtain ⟨_,rfl⟩ := ordered_inj (M := V) eq'
    rw [read dc km jo,read cc km io]
    exact ranks _ _ _ _ _ child tag (km.2 _ io).2 (km.2 _ jo).2
  obtain ⟨l,h,b⟩ := sharp_child_tags V
  rcases edge with x|x|x
  · exact lower l ((G.fl.2 _ _ cc dc).mp x)
  · exact lower h ((G.fr.2 _ _ cc dc).mp x)
  · exact lower b ((G.body.2 _ _ cc dc).mp x)

theorem sharp_actual_em_padded_rank_def (tr : V.isTrans U) (sub : V.sub H U)
    (wh : V.mem V.omega H) (ch : V.mem C H)
    (r : V.Rel C V.omega L (sharpEMPaddedRankRead V)) :
    emSlotDef V U H L := by
  let w := push C (V.env V.omega)
  have vh (j : Nat) : V.mem (w j) H := by
    cases j with
    | zero => exact ch
    | succ _ => exact wh
  let test (s : Nat → V.obj) := ∃ c, V.mem c (s 1) ∧ ∃ n, V.mem n (s 2) ∧
    s 0 = V.ordered c n ∧ ∃ e, V.mem e U ∧ ∃ k, V.mem k U ∧ ∃ i, V.mem i U ∧
      ∃ g, V.mem g U ∧ g = V.ordered e k ∧ c = V.ordered g i ∧ V.atPair k i n
  refine emGD.slot sub w vh test ?_ ?_
  · unfold test
    emGrammarD tr
  intro z _
  constructor
  · intro zl
    obtain ⟨c,n,cc,nw,rfl⟩ := r.1 _ zl
    obtain ⟨e,k,i,_,rfl,rfl,h⟩ := (r.2 _ _ cc nw).mp zl
    obtain ⟨gu,iu⟩ := emGD.parts tr (tr _ (sub _ ch) _ cc)
    obtain ⟨eu,ku⟩ := emGD.parts tr gu
    exact ⟨_,cc,n,nw,rfl,e,eu,k,ku,i,iu,_,gu,rfl,rfl,h⟩
  · rintro ⟨c,cc,n,nw,rfl,e,_,k,_,i,_,g,_,a,b,h⟩
    exact (r.2 _ _ cc nw).mpr ⟨e,k,i,g,a,b,h⟩

/-- The identical graph is an element of every marked limit above
omega, even when the mark varies between histories. -/
theorem sharp_actual_em_limit_rank_mem (oa : V.Ordinal a)
    (lim : ¬ ∃ i, V.mem i a ∧ a = V.succ i)
    (level : relativeLast V (sharpMarkedDefBase V A) a U) (wu : V.mem V.omega U)
    (p : V.Product V.omega V.omega P) (stock : sharpEMPaddedCodes V P C)
    (r : V.Rel C V.omega L (sharpEMPaddedRankRead V)) : V.mem L U := by
  obtain ⟨F,hist,last⟩ := level
  have tr {i W} (ia : V.mem i a) (iw : V.atPair F i W) :=
    (sharp_actual_em_history_stages oa hist i ((V.mem_succ _ _).mpr (.inl ia)) W iw).1
  obtain ⟨i,B,ia,ib,wb,children,masks,cb⟩ :=
    sharp_actual_em_limit_codes oa lim hist last wu p stock
  have tb := tr ia ib
  have d := sharp_actual_em_padded_stock_def tb (H := B) (fun _ h => h)
    wb (tb _ wb) children masks p stock
  obtain ⟨J,ja,jj,bj,_⟩ := sharp_actual_em_limit_next oa lim hist last ia ib
  have cj := sharp_actual_em_step_slot bj cb d
  have wj := sharp_em_marked_def_base_contains_transitive bj tb _ wb
  obtain ⟨k,X,ka,kx,jx,pairs⟩ := sharp_actual_em_limit_pairs oa lim hist last ja jj
  obtain ⟨_,_,_,step,sub⟩ := sharp_actual_em_limit_next oa lim hist last ka kx
  have defn := sharp_actual_em_padded_rank_def (tr ka kx) (H := X) (fun _ h => h)
    (jx _ wj) (jx _ cj) r
  apply sub
  refine sharp_actual_em_step_slot step ?_ defn
  intro z zl
  obtain ⟨c,n,cc,nw,rfl⟩ := r.1 _ zl
  exact pairs _ _ (tr ja jj _ cj _ cc) (tr ja jj _ wj _ nw)

theorem sharp_actual_em_uniform_rank (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (v 0)) (G : SharpEMGrammarAt V A v K) :
    ∃ L, SharpEMGrammarAt V A v L ∧ V.Rel (v 0) V.omega L (sharpEMPaddedRankRead V) ∧
      ∀ a U, V.Ordinal a → (¬ ∃ i, V.mem i a ∧ a = V.succ i) →
        relativeLast V (sharpMarkedDefBase V A) a U → V.mem V.omega U → V.mem L U := by
  obtain ⟨R,g,r⟩ := sharp_actual_em_padded_rank stock G
  exact ⟨R,g,r,fun _ _ oa lim level wu => sharp_actual_em_limit_rank_mem oa lim level wu p stock r⟩

theorem sharp_actual_em_limit_rank (oa : V.Ordinal a)
    (lim : ¬ ∃ i, V.mem i a ∧ a = V.succ i)
    (level : relativeLast V (sharpMarkedDefBase V A) a U) (wu : V.mem V.omega U)
    (p : V.Product V.omega V.omega P) (stock : sharpEMPaddedCodes V P (v 0))
    (G : SharpEMGrammarAt V A v K) : ∃ L, SharpEMGrammarAt V A v L ∧ V.mem L U := by
  obtain ⟨R,g,_,u⟩ := sharp_actual_em_uniform_rank p stock G
  exact ⟨R,g,u a U oa lim level wu⟩

end IU13B2.Dyadic.InternalTree.Loom
