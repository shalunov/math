import BranchSupport16410

/-! A common literal projection of all realized labels. Pullback along
the same projection makes the branch metrics agree on overlaps. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {k W F X Y Z f g d e h p i x y : M.obj}
variable {T : SignedGroupChart M k} {U : SignedGroupChart M W}

structure Projection (U : SignedGroupChart M W) (T : SignedGroupChart M k) (p h : M.obj) : Prop where
  words : Renames U T p h
  project : ∀ d f, Branch M k W d f → ∀ i, M.mem i k → M.app p (M.app f i) = i

theorem common_projection (T : SignedGroupChart M k) (U : SignedGroupChart M W)
    (n : PrefixNodes M k F W) : ∃ p h, Projection U T p h := by
  obtain ⟨R,r⟩ := M.relate W k (M.env k) (fun s => ∃ b, s 0 = M.ordered (s 1) b) (by sets16410)
  change M.Rel W k R (fun u i => ∃ b, u = M.ordered i b) at r
  obtain ⟨p,P,read⟩ := select r (fun u hu => by
    obtain ⟨_,i,_,hi,_,b,_,eq,_⟩ := (n _).mp hu
    exact ⟨i,hi,b,eq⟩)
  obtain ⟨h,H⟩ := rename_words U T P
  refine ⟨p,h,H,?_⟩
  intro d f B i hi
  obtain ⟨_,a⟩ := read _ (B.graph.2 _ hi).1
  obtain ⟨_,_,_,b,_⟩ := B.read _ hi
  exact (ordered_inj (a.symm.trans b)).1

theorem Projection.section_map (P : Projection U T p h) (B : Branch M k W d f) (A : Image M k f X) :
    ∃ r, Embedding T.group U.group r ∧
      ∀ w, M.mem w T.group.carrier → M.app h (M.app r w) = w ∧ Over M X (M.app r w) := by
  obtain ⟨r,R⟩ := rename_words T U B.graph
  have fixed := rename_retract R P.words (P.project d f B)
  refine ⟨r,⟨R.2.1,?_⟩,?_⟩
  · intro w v hw hv eq
    exact (fixed w hw).symm.trans ((congrArg (M.app h) eq).trans (fixed v hv))
  intro w hw
  have all := (over_iff T T (fun _ h => h) hw).mpr hw
  exact ⟨fixed w hw,R.over (fun _ h => h) (image_sub B.graph A)
    (fun i hi => (A _).mpr ⟨_,hi,(B.graph.2 _ hi).2⟩) hw all⟩

theorem Projection.shared (P : Projection U T p h) (hk : M.Ordinal k)
    (B : Branch M k W d f) (C : Branch M k W e g)
    (D : MetricCuts T.group d) (E : MetricCuts T.group e)
    (a : Image M k f X) (b : Image M k g Y)
    (hx : M.mem x U.group.carrier) (hy : M.mem y U.group.carrier)
    (ax : Over M X x) (ay : Over M X y) (bx : Over M Y x) (by' : Over M Y y) (q : Radius M) :
    q.small d (M.app h x) (M.app h y) ↔ q.small e (M.app h x) (M.app h y) := by
  rcases branch_support U hk B.graph a hx hy ax ay bx by' with ⟨rfl,rfl⟩|⟨i,Z,hi,hit,v,ox,oy⟩
  · have t := (P.words.2.1.1.2 _ U.group.unit_mem).1
    exact ⟨fun _ => E.diag _ t _,fun _ => D.diag _ t _⟩
  have same := (shared_subalphabet B C hk hi hit v b).1
  have m (j) (hj : M.mem j Z) : M.mem (M.app p j) (M.succ i) := by
    obtain ⟨l,hl,r⟩ := (v _).mp hj
    rw [← map_at B.graph r,P.project _ _ B _ (succ_scope hk hi _ hl)]
    exact hl
  have restore {w} (hw : M.mem w U.group.carrier) (ov : Over M Z w) :=
    P.words.over (image_sub B.graph v) (succ_scope hk hi) m hw ov
  exact B.agree_diagram C hi same
    ((test_over_iff (q := rc q)).mpr ⟨restore hx ox,restore hy oy⟩)

def ClosedLabels (M : ZFCModel.{0}) (k W F X : M.obj) : Prop :=
  ∀ d f, M.mem d F → Branch M k W d f → ∀ i j, M.mem i k → M.mem j i →
    M.mem (M.app f i) X → M.mem (M.app f j) X

theorem image_closed (hk : M.Ordinal k) (B : Branch M k W d f) (H : Image M k f X) :
    ClosedLabels M k W F X := by
  intro e g _ C i j hi ji hit
  obtain ⟨Z,z⟩ := image_of_sub C.graph (succ_scope hk hi)
  exact (shared_subalphabet C B hk hi hit z H).2 _
    ((z _).mpr ⟨_,(M.mem_succ _ _).mpr (.inl ji),(C.graph.2 _ (hk.1 _ hi _ ji)).2⟩)

theorem branch_in_union (U : SignedGroupChart M W) (hk : M.Ordinal k)
    (left : ClosedLabels M k W F X) (right : ClosedLabels M k W F Y)
    (join : ∀ z, M.mem z Z ↔ M.mem z X ∨ M.mem z Y)
    (B : Branch M k W d f) (hd : M.mem d F) {A : M.obj} (a : Image M k f A)
    (hx : M.mem x U.group.carrier) (hy : M.mem y U.group.carrier)
    (ax : Over M A x) (ay : Over M A y) (zx : Over M Z x) (zy : Over M Z y) :
    (Over M X x ∧ Over M X y) ∨ (Over M Y x ∧ Over M Y y) := by
  rcases branch_support U hk B.graph a hx hy ax ay zx zy with ⟨rfl,rfl⟩|⟨i,R,hi,hit,v,ox,oy⟩
  · have u : Over M X U.group.id := by
      rw [U.identity]
      intro n l j a z s eq h
      obtain ⟨rfl,rfl⟩ := ordered_inj eq
      exact (M.laws.empty_spec _ h).elim
    exact .inl ⟨u,u⟩
  have cover {H} (c : ClosedLabels M k W F H) (hi' : M.mem (M.app f i) H) :
      Over M H x ∧ Over M H y := by
    have sub : M.sub R H := by
      intro z hz
      obtain ⟨j,jm,jz⟩ := (v _).mp hz
      rw [← map_at B.graph jz]
      rcases (M.mem_succ _ _).mp jm with lt|rfl
      · exact c d f hd B i j hi lt hi'
      exact hi'
    exact ⟨support_mono sub ox,support_mono sub oy⟩
  exact ((join _).mp hit).imp (cover left) (cover right)
end IU16410.DouchaMixed
