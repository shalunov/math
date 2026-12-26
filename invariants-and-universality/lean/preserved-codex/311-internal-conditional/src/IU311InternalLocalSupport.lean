import IU311InternalMinimalWitness

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 10400

variable {d layout x y u n H L : M.obj}

theorem mark_transport_to_colored_board (rich : Rich M d layout)
    (hx : ArrayOn M d x) (hy : ArrayOn M d y) (ix : Injects M d x) (iy : Injects M d y)
    (sm : Small M u) (sub : M.sub u x)
    (same : ∀ i, M.mem i d → M.mem (M.ordered i (read M x i)) u →
      ∃ j, M.mem j d ∧ read M y j = read M x i ∧ read M layout j = read M layout i)
    (obs : ∀ x, ArrayOn M d x → read M L x = observed M n H d layout x)
    {w : M.obj} (label : M.mem w (Labels M d u L)) :
    ∃ v, Small M v ∧ M.sub v y ∧ M.mem w (Labels M d v L) := by
  obtain ⟨a,ha,ad,rfl⟩ := mark_domain hx sm sub
  have orig := restrict_array ad hx
  have io : Injects M a (fixSlots M a x) := by
    intro i j hi hj eq
    rw [read_fixed _ _ _ hi,read_fixed _ _ _ hj] at eq
    exact ix _ _ (ad _ hi) (ad _ hj) eq
  have leg (i) (hi : M.mem i a) :
      ∃ j, M.mem j d ∧ read M y j = read M (fixSlots M a x) i ∧ read M layout j = read M layout i := by
    rw [read_fixed _ _ _ hi]
    exact same i (ad _ hi) ((orig.1 _).mpr ⟨i,hi,by rw [read_fixed _ _ _ hi]⟩)
  obtain ⟨b,f,iso⟩ := extract_source_mark hy iy ha ad orig io leg
  have fs := ha.image (f:=read M f) ((V.const f).rd (V.root M)) (b:=b) iso.onto
  refine ⟨_,marked_graph_small fs iso.target,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := (iso.target.1 _).mp hz
    rw [read_fixed _ _ _ hi]
    exact (hy.1 _).mpr ⟨i,iso.bSub _ hi,rfl⟩
  · obtain ⟨wr,ok⟩ := (mem_labels _ _ _ _).mp label
    exact (mem_labels _ _ _ _).mpr ⟨wr,(arbitrary_mark_available rich iso obs).mp ok⟩

theorem values_seen_of_enumerated {layout t x u : M.obj}
    (en : Enumerates M d layout n t x)
    (occupied : ∀ i, M.mem i d → read M layout i ≠ M.empty)
    (sub : M.sub u x) :
    ∀ z, M.mem z (Values M u) → Seen M n t z := by
  intro z hz
  obtain ⟨_,i,mem⟩ := (mem_values _ _).mp hz
  obtain ⟨j,hj,e⟩ := (en.1.1 _).mp (sub _ mem)
  obtain ⟨rfl,rfl⟩ := op_inj e
  exact seen_of_color (occupied _ hj) (en.2.2.1 _ hj)

theorem least_payload_seen {I ar L J len O P K w S i t : M.obj}
    (mix : OnMixedCopy M I ar L J len O P K) (fam : Family M I ar L (Xh M))
    (least : LeastPhysical M I ar L P w S)
    (hi : M.mem i I) (ht : Vector M (read M ar i) t) (it : Injects M (read M ar i) t)
    (occur : InList M ar L (build M (rawBank M P)) i t w) :
    ∀ z, M.mem z (Payload M (rawBank M P) S) → Seen M (read M ar i) t z := by
  obtain ⟨q,x,u,h,_,en⟩ := actual_witness_for_occurrence mix fam hi ht it occur
  have sub := least.below _ ((witnessValueSets_iff I ar L P w (Values M u)).mpr ⟨q,i,x,u,h,rfl⟩)
  exact payload_seen (rawSupply mix.1).1 ht
    (fun z hz => values_seen_of_enumerated en (fun i hi => (pattern_genuine q i hi).2)
      h.2.2.2.2.2.2.1 z (sub _ hz))

theorem least_payload_local_forward {I ar L J len O P K w S i t t' : M.obj}
    (mix : OnMixedCopy M I ar L J len O P K) (fam : Family M I ar L (Xh M))
    (least : LeastPhysical M I ar L P w S)
    (hi : M.mem i I) (ht : Vector M (read M ar i) t) (it : Injects M (read M ar i) t)
    (ht' : Vector M (read M ar i) t') (it' : Injects M (read M ar i) t')
    (shape : EqualShape M (read M ar i) t t')
    (agree : ∀ r, M.mem r (Payload M (rawBank M P) S) → ∀ j, M.mem j (read M ar i) →
      (M.mem r (read M t j) ↔ M.mem r (read M t' j)))
    (in' : InList M ar L (build M (rawBank M P)) i t w) :
    InList M ar L (build M (rawBank M P)) i t' w := by
  obtain ⟨q,x,u,h,orig,en⟩ := actual_witness_for_occurrence mix fam hi ht it in'
  obtain ⟨p,hp,_,vals⟩ := physical_least_restrict mix least h
  let d := patternDomain M q
  let lay := patternLayout M q
  let n := (lo q).v
  have ni : read M ar i = n := hp.2.1
  have en' : Enumerates M d lay n (act M (build M (rawBank M P)) n t) x := ni ▸ en
  have same : patternColumns M q = shapeRoster M n t' := by
    rw [← ni]
    exact orig.trans (same_shapeRoster shape)
  have niQ : read M ar i = (lo q).v := ni
  have htQ : Vector M (lo q).v t' := niQ ▸ ht'
  have itQ : Injects M (lo q).v t' := niQ ▸ it'
  obtain ⟨y,yg⟩ := mix.2.1 q t' htQ same (view M M.empty)
  have all := payload_transport (rawSupply mix.1).1 ht ht' agree
  rw [ni] at all
  have moveData (k : M.obj) (kd : M.mem k d) (mem : M.mem (M.ordered k (read M x k)) p) :
      ∃ j, M.mem j d ∧ read M y j = read M x k ∧ read M lay j = read M lay k := by
    have value : M.mem (read M x k) S := vals ▸ (mem_values _ _).mpr ⟨hp.2.2.1.2 _ kd,k,mem⟩
    have old := en'.2.2.1 _ kd
    have newSeen : Seen M n (act M (build M (rawBank M P)) n t') (read M x k) := by
      obtain ⟨j,jn,occ⟩ := seen_of_color (pattern_genuine q k kd).2 old
      exact ⟨j,jn,(all _ value _ jn).mp occ⟩
    obtain ⟨j,jd,e⟩ := yg.1.2.2.2 _ newSeen
    have new := yg.1.2.2.1 _ jd
    rw [e] at new
    refine ⟨j,jd,e,M.ext _ _ (fun i => ?_)⟩
    exact (new i).trans ((and_congr_right (fun inside => (all _ value _ inside).symm)).trans (old i).symm)
  obtain ⟨v,vs,vy,label⟩ := mark_transport_to_colored_board (pattern_rich q) hp.2.2.1 yg.1.1
    hp.2.2.2.1 yg.1.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 moveData
    (listAtPattern_matches niQ) hp.2.2.2.2.2.2.2
  have oldOut := (yg.2.2.1 i hi ni w).mpr ⟨v,vs,vy,label⟩
  rw [listAtPattern_matches niQ _ yg.1.1,raw_observed mix.1 htQ itQ yg.1] at oldOut
  unfold InList
  rwa [niQ]

theorem actual_support_and_local {I ar L J len O P K w : M.obj}
    (mix : OnMixedCopy M I ar L J len O P K) (fam : Family M I ar L (Xh M))
    (occ : Occurs M I ar L (build M (rawBank M P)) w) :
    ∃ F, Small M F ∧ Support M I ar L (build M (rawBank M P)) w F ∧
      Local M I ar L (build M (rawBank M P)) w F := by
  obtain ⟨S,least⟩ := genuine_least_physical mix fam occ
  let F := Payload M (rawBank M P) S
  have sm := finite_payload (rawSupply mix.1).1 least.finite
  have local'
      (i : M.obj) (hi : M.mem i I) (t t' : M.obj)
      (ht : Vector M (read M ar i) t) (ht' : Vector M (read M ar i) t')
      (it : Injects M (read M ar i) t) (it' : Injects M (read M ar i) t')
      (shape : EqualShape M (read M ar i) t t')
      (agree : ∀ r, M.mem r F → ∀ j, M.mem j (read M ar i) → (M.mem r (read M t j) ↔ M.mem r (read M t' j))) :
      InList M ar L (build M (rawBank M P)) i t w ↔ InList M ar L (build M (rawBank M P)) i t' w :=
    ⟨least_payload_local_forward mix fam least hi ht it ht' it' shape agree,
      least_payload_local_forward mix fam least hi ht' it' ht it (fun c => (shape c).symm)
        (fun r hr j hj => (agree r hr j hj).symm)⟩
  refine ⟨F,sm.1,?_,local'⟩
  intro r
  refine ⟨fun hr i hi t ht it hit => least_payload_seen mix fam least hi ht it hit r hr,fun h => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨i,hi,t,ht,it,hit⟩ := occ
  obtain ⟨j,hj,hr⟩ := h i hi t ht it hit
  have real := (ht.2 _ hj).sub _ hr
  obtain ⟨t',ht',it',shape,removed,agree⟩ := remove_unmarked ht it (fam.2.2.2 i hi).1 real no
    (fun z hz => least_payload_seen mix fam least hi ht it hit _ hz)
  exact removed (h i hi t' ht' it' ((local' i hi t t' ht ht' it it' shape agree).mp hit))

end IU311Internal

#print axioms IU311Internal.actual_support_and_local
