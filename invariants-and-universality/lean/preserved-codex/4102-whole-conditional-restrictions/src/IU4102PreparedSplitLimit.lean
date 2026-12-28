import IU4102PreparedSplitLabels

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101MarkerSpine
open IU4101CanonicalRawPoint IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101CanonicalLimitRoster
open IU4101CanonicalLimitPacket IU4101LimitMarkerDigits IU4101LimitEndpointPlacement
open IU4101CanonicalPaths IU4101LimitActualPath IU4101DepthSort IU4101OrderedNumericWords Classical
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M) {D₀ d t i : M.obj} {r k l : N M}

theorem stop_below (ia : M.mem i s.P.a) (pre : Below (bookOf s h) d t i)
    {v : M.obj} (vi : M.mem v i) : Stop s d t v := by
  intro x xv
  rcases xv with xv|rfl
  · exact pre x (IU4103.subOfLe (IU4101.leOrd s.trees.height (.inl ia)) (.inl vi) x xv)
  · exact pre _ vi

theorem copy_history (hr : Lim s r) (pre : Below (bookOf s h) d t (rank s.P.I r)) (a : N M) :
    let x := oldPackets s.P s.L s.B s.C s.E d r a
    ∃ b, let y := oldPackets s.P s.L s.B s.C s.E t r b
         lo x = lo y ∧ oldLabels x = oldLabels y ∧
         Cross s.P s.B s.C s.E d t r (liftedPathWords s.P s.L r x) (liftedPathWords s.P s.L r y) := by
  let b := tab (lo a) (shift s d t (pad a) r)
  have l : lo b = lo a := lo_tab _ _
  have sh (j : N M) (jh : j < lo a) :
      read M (pad b) j.v = (shift s d t (pad a) r j).v := by
    rw [(pad_spec b).2,padDigit,ite_eq_left (l.symm ▸ jh)]
    exact congrArg N.v (look_tab (graph_exists (shift_code s d t (pad a) r (Num.norm (V.root M)))) jh)
  have hops (j : N M) (_ : j < lo a) : Hop s d t (rungIndex s.P s.L r j) := by
    obtain ⟨ar,rel⟩ := rung_info s hr.1 hr.2 j
    exact rung_hop s (stop_below s h (active_mem hr.1) pre (ladderRankBelow s.trees.ladders rel))
      (IU4101.leOrd s.trees.height (.inl (active_mem ar))) hr.1 hr.2 (.inr rfl)
  have len : lo (oldPackets s.P s.L s.B s.C s.E d r a) = lo (oldPackets s.P s.L s.B s.C s.E t r b) := by
    rw [oldPackets,oldPackets,lo_tab,lo_tab,l]
  refine ⟨b,len,cross_blocks s hr.1 hr.2 len ?_⟩
  intro j jh
  rw [oldPackets,lo_tab] at jh
  rw [old_packet_read _ _ _ _ _ _ _ _ jh,old_packet_read _ _ _ _ _ _ _ _ (l.symm ▸ jh)]
  exact along_display s hr.1 hr.2 hops sh jh

theorem face_slot (hd : M.mem d s.P.X) (hr : Lim s r) (p m f : N M) :
    ∃ k, rankedBranch s.P s.L s.W s.B s.C s.E d r k =
      branch s.P s.L s.W s.B s.C s.E d r p m f ∧
      Page s d d r (limitViewAt s.P s.L s.W s.B s.C s.E d r k) (face s d r p m f) := by
  have onto := limit_roster_actual (B:=s.B) (C:=s.C) (E:=s.E) (D:=d)
    s.trees s.zero s.allocation hr.1 hr.2
  let v := branch s.P s.L s.W s.B s.C s.E d r p m f
  obtain ⟨k,ev⟩ := (onto.2.2.2 v).mpr ⟨cp p (cp m f),by simp only [branchAt,lo_cp,hi_cp]; rfl⟩
  have same : rankedBranch s.P s.L s.W s.B s.C s.E d r k = v := (onto.2.2.1 k).symm.trans ev
  exact ⟨k,same,path_alias s hd hr.1 hr.2 same⟩

theorem page_match (ht : M.mem t s.P.X) (hr : Lim s r)
    (pre : Below (bookOf s h) d t (rank s.P.I r)) {p m f g : N M}
    (free : Cross s.P s.B s.C s.E d t r f g) :
    ∃ l, Page s d t r (face s d r p m f) (limitViewAt s.P s.L s.W s.B s.C s.E t r l) := by
  obtain ⟨b,len,lab,old⟩ := copy_history s h hr pre p
  obtain ⟨l,_,label,word⟩ := face_slot s ht hr b m g
  have el : lo (face s d r p m f) = lo (face s t r b m g) := by
    simp only [face,IU4101CanonicalLimitPacket.view,lo_cp,endpointLabelBody,free.1,len,lab]
  have ew : Cross s.P s.B s.C s.E d t r (hi (face s d r p m f)) (hi (face s t r b m g)) := by
    simp only [face,IU4101CanonicalLimitPacket.view,hi_cp]
    exact cross_append old free
  exact ⟨l,el.trans label.symm,cross_chain ew (IU4101Lock.cross_reverse word)⟩

theorem limit_view (hr : Lim s r) :
    SameView (bookOf s h) d t (rank s.P.I r) k l ↔
    Page s d t r (limitViewAt s.P s.L s.W s.B s.C s.E d r k)
      (limitViewAt s.P s.L s.W s.B s.C s.E t r l) := by
  simp only [SameView,width,letter,term,bookOf,lowerView,ite_eq_right hr.2.1,
    ite_eq_left hr.2,rank_index_read hr.1]
  rfl

theorem limit_shared (ht : M.mem t s.P.X) (hr : Lim s r)
    (pre : Below (bookOf s h) d t (rank s.P.I r)) (k : N M) :
    Matched (bookOf s h) d t (rank s.P.I r) k ↔ OnShared (bookOf s h) d t (rank s.P.I r) k := by
  refine ⟨fun ⟨_,p⟩ => same_onShared _ p,?_⟩
  intro on
  have all := (onShared_iff _).mp on
  let a := codeAt s.P s.L s.W s.B s.C s.E d r k
  let u := hi (hi a)
  let b := oldPackets s.P s.L s.B s.C s.E d r (lo a)
  let w := liftedPathWords s.P s.L r b
  simp only [width,letter,term,alphabet,letters,bookOf,lowerView,ite_eq_right hr.2.1,
    ite_eq_left hr.2,rank_index_read hr.1,limitViewAt,IU4101CanonicalLimitPacket.view,hi_cp] at all
  have free (j : N M) (hj : j < lo u) :
      M.mem (symbolAt s.P s.B s.C s.E d r (look u j)) (Alphabet s.P s.B s.C s.E t r) := by
    obtain ⟨q,qh,eq⟩ := (append_members w u _).mpr (.inr ⟨j,hj,rfl⟩)
    exact eq ▸ all q qh
  obtain ⟨g,eg⟩ := copy_word s free
  obtain ⟨l,ev⟩ := page_match s h ht hr pre (p:=lo a) (m:=lo (hi a)) eg
  exact ⟨l,(limit_view s h hr).mpr ev⟩

def Starts (b : Book M) (d i : M.obj) (k pref : N M) :=
  ∀ j : N M, j < lo pref → read M (rawPath i (prepared b d) k) j.v = (look pref j).v

theorem limit_slots (act : Actual s h D₀) (hd : M.mem d s.P.X) (hr : Lim s r)
    (p f bound : N M) :
    ∃ k, bound ≤ k ∧ Starts (bookOf s h) d (rank s.P.I r) k p ∧
      ∃ m, Page s d d r (limitViewAt s.P s.L s.W s.B s.C s.E d r k) (face s d r p m f) := by
  refine unbounded_of_scalar (bookOf s h) d (rank s.P.I r) _ ?_ bound
  intro m
  obtain ⟨k,eq,pg⟩ := face_slot s hd hr p m f
  refine ⟨k,?_,?_,m,pg⟩
  · dsimp only [term,bookOf,lowerView]
    rw [ite_eq_right hr.2.1,ite_eq_left hr.2,rank_index_read hr.1,pg.1]
    simp only [face,IU4101CanonicalLimitPacket.view,lo_cp]
    exact cpL _ _
  · have start := (actual_canonical_branch (B:=s.B) (C:=s.C) (E:=s.E) (D:=d) s.trees
      s.zero s.allocation hr.1 hr.2 p m f).2.1
    have path := (canonical_limit_paths (P:=s.P) (T:=s.T) (B:=s.B) (C:=s.C) (E:=s.E) (D:=d)
      act.raw h.table s.trees s.zero s.allocation (active_mem hr.1) hr.2).1 k
    rw [rank_index_read hr.1,eq] at path
    unfold Starts
    dsimp only [prepared,bookOf]
    rw [path]
    exact start

theorem limit_common_many (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (hr : Lim s r) (pre : Below (bookOf s h) d t (rank s.P.I r)) (p bound : N M) :
    ∃ k, bound ≤ k ∧ Starts (bookOf s h) d (rank s.P.I r) k p ∧
      OnShared (bookOf s h) d t (rank s.P.I r) k := by
  let u := cp (0 : N M) 0
  have free : Cross s.P s.B s.C s.E d t r u u :=
    ⟨rfl,fun j jh => (lt0 j ((lo_cp (0 : N M) 0) ▸ jh)).elim⟩
  obtain ⟨k,large,start,m,lab,word⟩ := limit_slots s h act hd hr p u bound
  obtain ⟨l,label,word'⟩ := page_match s h ht hr pre (p:=p) (m:=m) free
  exact ⟨k,large,start,same_onShared _ ((limit_view s h (l:=l) hr).mpr
    ⟨lab.trans label,cross_chain word word'⟩)⟩

theorem limit_private_many (act : Actual s h D₀) (hd : M.mem d s.P.X) (hr : Lim s r)
    (priv : Private (bookOf s h) d t (rank s.P.I r)) (p bound : N M) :
    ∃ k, bound ≤ k ∧ Starts (bookOf s h) d (rank s.P.I r) k p ∧
      ¬ OnShared (bookOf s h) d t (rank s.P.I r) k := by
  obtain ⟨x,hx,no⟩ := priv
  dsimp only [alphabet,letters,bookOf] at hx no
  rw [rank_index_read hr.1] at hx no
  obtain ⟨u,rfl⟩ := (alphabet_members _ _ _ _ _ _ _).mp hx
  obtain ⟨k,large,start,m,_,word⟩ := limit_slots s h act hd hr p (single u) bound
  simp only [face,IU4101CanonicalLimitPacket.view,hi_cp] at word
  obtain ⟨j,jh,eq⟩ := occurs_semantic s word (occurs_append s (occurs_single s u))
  refine ⟨k,large,start,?_⟩
  intro on
  have all := (onShared_iff _).mp on
  simp only [width,letter,term,alphabet,letters,bookOf,lowerView,ite_eq_right hr.2.1,
    ite_eq_left hr.2,rank_index_read hr.1] at all
  exact no (eq ▸ all j jh)

theorem limit_pair (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (hr : Lim s r) (pre : Below (bookOf s h) d t (rank s.P.I r)) :
    let i := rank s.P.I r
    ∃ c c', SharedLabels M.omega s.P.a s.L s.W i c (Private (bookOf s h) d t i) ∧
      SharedLabels M.omega s.P.a s.L s.W i c' (Private (bookOf s h) t d i) ∧
      ∀ k l : N M, SharedIndex c c' k.v l.v ↔ SameView (bookOf s h) d t i k l := by
  have none (m n : M.obj) : Siblings M.omega s.P.a s.L s.W (rank s.P.I r) m n := by
    have no (k u l : M.obj) : ¬ PhysicalParent M.omega s.P.a s.L s.W (rank s.P.I r) k u l := by
      rintro ⟨_,_,_,_,_,_,⟨_,_,_,_,_,ni,_⟩,_⟩
      exact hr.2.2 (tripleRankIsSucc s.P.H s.P.hw s.zero (s.allocation _ _ _ ni))
    exact fun u l => ⟨fun p => (no m u l p).elim,fun p => (no n u l p).elim⟩
  apply root_pair s h act hd ht (active_mem hr.1) none (limit_shared s h ht hr pre)
    (limit_shared s h hd hr (lower_symm _ pre))
  · intro bound
    obtain ⟨k,l,_,ok⟩ := limit_common_many s h act hd ht hr pre 0 bound
    exact ⟨k,l,ok⟩
  · intro priv bound
    obtain ⟨k,l,_,ok⟩ := limit_private_many s h act hd hr priv 0 bound
    exact ⟨k,l,ok⟩
  · intro priv bound
    obtain ⟨k,l,_,ok⟩ := limit_private_many s h act ht hr priv 0 bound
    exact ⟨k,l,ok⟩

#print axioms limit_shared
#print axioms limit_common_many
#print axioms limit_private_many
#print axioms limit_pair
end IU4102PreparedSplit
