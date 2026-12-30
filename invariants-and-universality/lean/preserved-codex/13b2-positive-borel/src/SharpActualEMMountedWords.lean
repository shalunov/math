import SharpActualEMSupportHull
import SharpActualEMTransport
import SharpActualEMProjection
import SharpRelativization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J : V.obj}
  {B Move Fixed Key Words α : V.obj}

/-- An exact marked alphabet, its internal word stock and the common
assignment map. The upper endpoint γ is one of the named constants. -/
structure SharpEMMount (V : ZFCModel.{0}) (B Move γ A Fixed Key Words Z α Y : V.obj) : Prop where
  names : ∀ x, V.mem x Fixed ↔ V.mem x (V.succ γ) ∨ x = A
  key : ∀ z, V.mem z Key ↔ (∃ i, V.mem i B ∧ z = V.ordered V.empty i) ∨
    (∃ x, V.mem x Fixed ∧ z = V.ordered (V.succ V.empty) x)
  words : ∀ w, V.mem w Words ↔ V.Map w V.omega Key
  seed : ∀ x, V.mem x Z ↔ V.mem x Fixed ∨ ∃ i, V.mem i B ∧ V.app Move i = x
  mounted : V.Map α Words Y
  mov : ∀ w n i, V.mem w Words → V.mem n V.omega → V.mem i B →
    V.atPair w n (V.ordered V.empty i) → V.app (V.app α w) n = V.app Move i
  fix : ∀ w n x, V.mem w Words → V.mem n V.omega → V.mem x Fixed →
    V.atPair w n (V.ordered (V.succ V.empty) x) → V.app (V.app α w) n = x
  full : ∀ a, V.Map a V.omega Z ↔ ∃ w, V.mem w Words ∧ V.app α w = a

-- Private specialization of the original first proof in
-- SharpActualCanonicalTermTickets. Only the actual tagged operands are used.
private def emTagged (V : ZFCModel.{0}) (W moving fixed : V.obj) : Prop :=
  ∀ z, V.mem z W ↔
    (∃ i, V.mem i moving ∧ z = V.ordered V.empty i) ∨
    (∃ x, V.mem x fixed ∧ z = V.ordered (V.succ V.empty) x)

/-- The internally coded assignment literally shifts only movement addresses.
The fixed ordinal and set parameter slots are not reselected. -/
private theorem emAssign {Key I Fixed U word Move : V.obj}
    (key : emTagged V Key I Fixed) (wm : V.Map word V.omega Key)
    (mm : V.Map Move I U) (fu : V.sub Fixed U) :
    ∃ A, V.Map A V.omega U ∧
      (∀ n i, V.mem n V.omega → V.mem i I → V.atPair word n (V.ordered V.empty i) →
        V.app A n = V.app Move i) ∧
      (∀ n x, V.mem n V.omega → V.mem x Fixed →
        V.atPair word n (V.ordered (V.succ V.empty) x) → V.app A n = x) := by
  let z := V.empty
  let o := V.succ z
  have distinct : z ≠ o := (V.succ_ne z).symm
  let p (n x : V.obj) :=
    (∃ i, V.mem i I ∧ V.atPair word n (V.ordered z i) ∧ V.atPair Move i x) ∨
    (V.mem x Fixed ∧ V.atPair word n (V.ordered o x))
  let env := push word (push Move (push I (push Fixed (push z (V.env o)))))
  let form (s : Nat → V.obj) :=
    (∃ i, V.mem i (s 4) ∧ V.atPair (s 2) (s 0) (V.ordered (s 6) i) ∧ V.atPair (s 3) i (s 1)) ∨
    (V.mem (s 1) (s 5) ∧ V.atPair (s 2) (s 0) (V.ordered (s 7) (s 1)))
  have fd : V.D form := by
    unfold form
    apply D.either
    · apply D.some
      apply D.both (D.atom V 0 5)
      apply D.both
      · have d : V.D (fun s => ∃ u, u = V.ordered (s 7) (s 0) ∧ V.atPair (s 3) (s 1) u) :=
          D.some ((D.orderedEq V 0 8 1).both (D.atPair V 4 2 0))
        exact D.congr d (fun _ => ⟨fun ⟨_,e,h⟩ => e ▸ h,fun h => ⟨_,rfl,h⟩⟩)
      · exact D.atPair V 4 0 2
    · apply D.both (D.atom V 1 5)
      have d : V.D (fun s => ∃ u, u = V.ordered (s 7) (s 1) ∧ V.atPair (s 2) (s 0) u) :=
        D.some ((D.orderedEq V 0 8 2).both (D.atPair V 3 1 0))
      exact D.congr d (fun _ => ⟨fun ⟨_,e,h⟩ => e ▸ h,fun h => ⟨_,rfl,h⟩⟩)
  obtain ⟨φ,fφ⟩ := fd
  let moveSlots : Nat → Nat := fun
    | 0 => 0 | 1 => 1 | n+2 => n+5
  have fd' : V.D (fun w => form (push (w 0) (push (w 1) (fun i => w (i+5))))) := by
    refine ⟨sharpRename moveSlots φ,fun w => ?_⟩
    have e : w ∘ moveSlots = push (w 0) (push (w 1) (fun i => w (i+5))) := by
      funext n
      rcases n with _|_|n <;> rfl
    exact (sharp_rename V.mem _ _ _).trans ((fφ _).trans (e ▸ Iff.rfl))
  obtain ⟨R,rr⟩ := V.relate V.omega U env form fd' 
  change V.Rel V.omega U R p at rr
  have uniq (n x y : V.obj) (hx : p n x) (hy : p n y) : y = x := by
    rcases hx with ⟨i,_,wi,ix⟩|⟨_,wx⟩ <;> rcases hy with ⟨j,_,wj,jy⟩|⟨_,wy⟩
    · have ij := (ordered_inj (M := V) ((map_at wm wi).symm.trans (map_at wm wj))).2
      subst j
      exact (map_at mm jy).symm.trans (map_at mm ix)
    · exact (distinct ((ordered_inj (M := V) ((map_at wm wi).symm.trans (map_at wm wy))).1)).elim
    · exact (distinct ((ordered_inj (M := V) ((map_at wm wj).symm.trans (map_at wm wx))).1)).elim
    · exact ((ordered_inj (M := V) ((map_at wm wy).symm.trans (map_at wm wx))).2)
  obtain ⟨rm,rp⟩ := rr.map (fun n nn => by
    obtain ⟨nk,wn⟩ := wm.2 n nn
    rcases (key _).mp nk with ⟨i,ii,ei⟩|⟨x,xf,ex⟩
    · obtain ⟨iu,im⟩ := mm.2 i ii
      have pr : p n (V.app Move i) := .inl ⟨i,ii,ei ▸ wn,im⟩
      exact ⟨_,iu,pr,fun y _ py => uniq _ _ _ pr py⟩
    · have pr : p n x := .inr ⟨xf,ex ▸ wn⟩
      exact ⟨x,fu _ xf,pr,fun y _ py => uniq _ _ _ pr py⟩)
  exact ⟨R,rm,fun n i nn ii e => (uniq _ _ _ (rp n nn) (.inl ⟨i,ii,e,(mm.2 i ii).2⟩)).symm,
    fun n x nn xf e => (uniq _ _ _ (rp n nn) (.inr ⟨xf,e⟩)).symm⟩

theorem sharp_actual_em_mount_at_seed (tr : V.isTrans U)
    (gu : V.mem γ U) (au : V.mem A U) (mm : V.Map Move B U) :
    ∃ Fixed Key Words Z α Y, V.sub Z U ∧ V.sub γ Z ∧ V.mem γ Z ∧ V.mem A Z ∧
      V.Map Move B Z ∧ SharpEMMount V B Move γ A Fixed Key Words Z α Y := by
  obtain ⟨Fixed,Key,names,key⟩ := sharp_actual_em_alphabet V B (V.succ γ) A
  have fu : V.sub Fixed U := by
    intro x xf
    rcases (names _).mp xf with xg|rfl
    · rcases (V.mem_succ _ _).mp xg with xg|rfl
      · exact tr _ gu _ xg
      · exact gu
    · exact au
  obtain ⟨Words,words⟩ := V.map_space V.omega Key
  obtain ⟨Y,stock⟩ := V.map_space V.omega U
  obtain ⟨α,am,mov,fix⟩ := sharp_actual_em_collect_assignments (Fixed := Fixed)
    (Words := Words) stock mm (fun w ww => emAssign key ((words w).mp ww) mm fu)
  obtain ⟨Z,zu,seed,full⟩ := sharp_actual_em_seed_assignments fu mm key words
    (fun _ h => (stock _).mp h) am mov fix
  have named (x : V.obj) (xf : V.mem x Fixed) := (seed _).mpr (.inl xf)
  refine ⟨Fixed,Key,Words,Z,α,Y,zu,?_,named γ ((names _).mpr (.inl ((V.mem_succ _ _).mpr (.inr rfl)))),
    named A ((names _).mpr (.inr rfl)),?_,names,key,words,seed,am,mov,fix,full⟩
  · exact fun i ig => named _ ((names _).mpr (.inl ((V.mem_succ _ _).mpr (.inl ig))))
  · exact ⟨mm.1,fun i ib => ⟨(seed _).mpr (.inr ⟨i,ib,rfl⟩),(mm.2 _ ib).2⟩⟩

/-- The same projection code supplies all named and moving constants
on the actual domain of the selector. -/
theorem sharp_actual_em_mounted_evaluation {Stock : V.obj}
    (mount : SharpEMMount V B Move γ A Fixed Key Words Z α Stock)
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J) :
    ∃ Terms L Eval C M, V.Product G.C Words Terms ∧ V.sub L Terms ∧ V.Map Eval L H ∧
      V.Map C Fixed L ∧ (∀ i, V.mem i Fixed → V.app Eval (V.app C i) = i) ∧
      V.Map M B L ∧ (∀ i, V.mem i B → V.app Eval (V.app M i) = V.app Move i) ∧
      ∀ c w, V.mem c G.C → V.mem w Words →
        let g := V.app α w
        (V.mem (V.ordered c w) L ↔ V.mem (V.ordered c g) P) ∧
        (∀ x, V.atPair Eval (V.ordered c w) x ↔ V.atPair Plus (V.ordered c g) x) ∧
        (V.atPair S c g ↔ V.atPair S' c (V.app J g)) := by
  obtain ⟨Terms,terms⟩ := V.cartesian G.C Words
  obtain ⟨L,Eval,em,sub,dom,edge⟩ := sharp_actual_em_compose_rows terms mount.mounted q.hull.choice.map
  have assn (w : V.obj) (ww : V.mem w Words) : V.Map (V.app α w) V.omega H :=
    sharp_em_map_widen ((mount.full _).mpr ⟨w,ww,rfl⟩) q.hull.seed
  have eh : V.Map Eval L H := by
    refine ⟨em.1,fun t tl => ⟨?_,(em.2 _ tl).2⟩⟩
    obtain ⟨c,w,cc,ww,rfl⟩ := (terms _).mp (sub _ tl)
    rw [← map_at q.hull.choice.map ((edge _ _ _ cc ww).mp (em.2 _ tl).2)]
    exact q.hull.closed _ _ (assn w ww) ((dom _ _ cc ww).mp tl)
  obtain ⟨p,pc,proj⟩ := sharp_actual_em_projection G
  have read (w : V.obj) (ww : V.mem w Words) :
      V.atPair Eval (V.ordered p w) (V.app (V.app α w) V.empty) := by
    let g := V.app α w
    have gu := sharp_em_map_widen (assn w ww) q.hull.inside
    have di := (q.old.nodes _).mpr ⟨p,g,pc,(q.old.env _).mpr gu,rfl⟩
    have xu := (gu.2 _ V.laws.infinity.1.1).1
    have val := (proj U A E D I S R W q.old g _ gu xu).mpr rfl
    have pi := (q.hull.choice.dom _).mpr ⟨di,_,xu,val⟩
    exact (edge _ _ _ pc ww).mpr ((q.hull.choice.graph _ _).mpr ⟨pi,xu,val,
      fun y yu h => .inl ((proj U A E D I S R W q.old g y gu yu).mp h).symm⟩)
  obtain ⟨C,cm,cr,_⟩ := sharp_actual_em_constant_terms (I := Fixed) (c := p)
    (tag := V.succ V.empty) mount.words eh (fun x xf => (mount.key _).mpr (.inr ⟨x,xf,rfl⟩))
    id (fun x w xf ww wx => mount.fix w _ x ww V.laws.infinity.1.1 xf wx ▸ read w ww)
  obtain ⟨M,mm,mr,_⟩ := sharp_actual_em_constant_terms (I := B) (c := p)
    (tag := V.empty) mount.words eh (fun i ib => (mount.key _).mpr (.inl ⟨i,ib,rfl⟩))
    (V.app Move) (fun i w ib ww wi => mount.mov w _ i ww V.laws.infinity.1.1 ib wi ▸ read w ww)
  exact ⟨Terms,L,Eval,C,M,terms,sub,eh,cm,cr,mm,mr,fun c w cc ww =>
    ⟨dom _ _ cc ww,fun x => edge _ _ x cc ww,q.truth c _ cc ((q.stock _).mpr (assn w ww))⟩⟩

/-- Store the complete diagram on one stock of moving and named words in
a single actual set. Read the very same set in the transitive collapse. -/
theorem sharp_actual_em_stored_diagram {Stock : V.obj}
    (mount : SharpEMMount V B Move γ A Fixed Key Words Z α Stock)
    (q : SharpEMRealized G U A O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Y J) :
    ∃ Theory, V.Rel G.C Words Theory (fun c w => V.atPair S c (V.app α w)) ∧
      V.Rel G.C Words Theory (fun c w => V.atPair S' c (V.app J (V.app α w))) ∧
      (∀ w n i, V.mem w Words → V.mem n V.omega → V.mem i B →
        V.atPair w n (V.ordered V.empty i) →
          V.app (V.app J (V.app α w)) n = V.app F (V.app Move i)) ∧
      ∀ w n x, V.mem w Words → V.mem n V.omega → V.mem x Fixed →
        V.atPair w n (V.ordered (V.succ V.empty) x) → V.app (V.app J (V.app α w)) n = x := by
  obtain ⟨L,r⟩ := V.relate G.C Words (push α (V.env S))
    (fun s => ∃ g, V.atPair (s 2) (s 1) g ∧ V.atPair (s 3) (s 0) g) (by int16410)
  change V.Rel G.C Words L (fun c w => ∃ g, V.atPair α w g ∧ V.atPair S c g) at r
  have old (c w : V.obj) (cc : V.mem c G.C) (ww : V.mem w Words) :
      V.atPair L c w ↔ V.atPair S c (V.app α w) := by
    exact (r.2 _ _ cc ww).trans
      ⟨fun ⟨g,wg,cg⟩ => (map_at mount.mounted wg).symm ▸ cg,
       fun cg => ⟨_,(mount.mounted.2 _ ww).2,cg⟩⟩
  have gy (w : V.obj) (ww : V.mem w Words) : V.mem (V.app α w) Y :=
    (q.stock _).mpr (sharp_em_map_widen ((mount.full _).mpr ⟨w,ww,rfl⟩) q.hull.seed)
  have slots (w n : V.obj) (ww : V.mem w Words) (nw : V.mem n V.omega) :
      V.app (V.app J (V.app α w)) n = V.app F (V.app (V.app α w) n) :=
    (map_at q.map (q.slots _ (gy w ww) n _ _
      (((q.stock _).mp (gy w ww)).2 _ nw).2
      (((q.new.env _).mp (q.transport.2 _ (gy w ww)).1).2 _ nw).2)).symm
  refine ⟨L,⟨r.1,old⟩,⟨r.1,fun c w cc ww => (old c w cc ww).trans (q.truth c _ cc (gy w ww))⟩,?_,?_⟩
  · intro w n i ww nw ib edge
    rw [slots w n ww nw,mount.mov _ _ _ ww nw ib edge]
  · intro w n x ww nw xf edge
    rw [slots w n ww nw,mount.fix _ _ _ ww nw xf edge]
    rcases (mount.names _).mp xf with xg|rfl
    · rcases (V.mem_succ _ _).mp xg with xg|rfl
      · exact q.fixed _ xg
      · exact q.bound
    · exact q.mark

end IU13B2.Dyadic.InternalTree.Loom
