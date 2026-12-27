import WordSupport16410

/-! Every finitely supported test in the intersection of a branch with
a covered alphabet lies in a single common initial segment, unless it
only concerns the empty word. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 44000000
set_option maxRecDepth 16000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {k W A B X Y f g i j d e x y : M.obj}

def Image (M : ZFCModel.{0}) (k f X : M.obj) : Prop :=
  ∀ x, M.mem x X ↔ ∃ i, M.mem i k ∧ M.atPair f i x

theorem dImage (M : ZFCModel.{0}) (k f X : Nat) :
    M.D (fun s => Image M (s k) (s f) (s X)) := by
  unfold Image
  sets16410

theorem image_of_sub (F : M.Map f k W) (sub : M.sub A k) : ∃ X, Image M A f X := by
  obtain ⟨X,a⟩ := M.cut W (push A (M.env f))
    (fun s => ∃ i, M.mem i (s 1) ∧ M.atPair (s 2) i (s 0)) (by sets16410)
  refine ⟨X,?_⟩
  intro z
  rw [a]
  exact ⟨fun h => h.2,fun ⟨j,hj,b⟩ => ⟨(map_at F b) ▸ (F.2 _ (sub _ hj)).1,j,hj,b⟩⟩

theorem image_sub (F : M.Map f k W) (u : Image M A f X) : M.sub X W := by
  intro x hx
  obtain ⟨_,_,hit⟩ := (u _).mp hx
  exact (pair_domain F hit).2

theorem image_mono (sub : M.sub A B) (u : Image M A f X) (v : Image M B f Y) : M.sub X Y := by
  intro x hx
  obtain ⟨j,hj,hit⟩ := (u _).mp hx
  exact (v _).mpr ⟨j,sub _ hj,hit⟩

theorem support_empty (U : SignedGroupChart M W) (hx : M.mem x U.group.carrier)
    (a : Over M X x) (b : Over M Y x) (empty : ¬∃ z, M.mem z X ∧ M.mem z Y) :
    x = U.group.id := by
  obtain ⟨n,l,rfl,hn,L,_⟩ := (U.word_iff _).mp hx
  have no (i) (hi : M.mem i n) : False := by
    obtain ⟨z,s,_,_,e⟩ := (U.signed.letters _).mp (L.2 _ hi).1
    exact empty ⟨z,a _ _ _ _ _ _ rfl (L.2 _ hi).2 e,b _ _ _ _ _ _ rfl (L.2 _ hi).2 e⟩
  have eq := M.laws.ext n M.empty (fun i => ⟨fun h => (no i h).elim,fun h => (M.laws.empty_spec i h).elim⟩)
  subst n
  rw [M.map_ext L (empty_map U.letters) (fun i h => (no i h).elim),U.identity]

theorem branch_support (U : SignedGroupChart M W) (hk : M.Ordinal k) (F : M.Map f k W)
    (u : Image M k f X) (hx : M.mem x U.group.carrier) (hy : M.mem y U.group.carrier)
    (ax : Over M X x) (ay : Over M X y) (bx : Over M Y x) (by' : Over M Y y) :
    (x = U.group.id ∧ y = U.group.id) ∨
      ∃ i Z, M.mem i k ∧ M.mem (M.app f i) Y ∧ Image M (M.succ i) f Z ∧ Over M Z x ∧ Over M Z y := by
  by_cases some : ∃ z, M.mem z X ∧ M.mem z Y
  case neg => exact .inl ⟨support_empty U hx ax bx some,support_empty U hy ay by' some⟩
  right
  obtain ⟨D,r⟩ := M.cut (M.power W) (push k (push f (M.env Y)))
    (fun s => ∃ i z A, M.mem i (s 1) ∧ M.atPair (s 2) i z ∧ M.mem z (s 3) ∧
      A = M.succ i ∧ Image M A (s 2) (s 0)) (by unfold Image; sets16410)
  have read (Z) : M.mem Z D ↔ ∃ i, M.mem i k ∧ M.mem (M.app f i) Y ∧ Image M (M.succ i) f Z := by
    rw [r]
    constructor
    · rintro ⟨_,i,z,_,hi,p,m,rfl,e⟩
      exact ⟨i,hi,(map_at F p).symm ▸ m,e⟩
    exact fun ⟨i,hi,m,e⟩ => ⟨(M.laws.power_spec _ _).mpr (image_sub F e),i,_,_,
      hi,(F.2 _ hi).2,m,rfl,e⟩
  have cover (v) (a : M.mem v X) (b : M.mem v Y) : M.mem v (M.sUnion D) := by
    obtain ⟨i,hi,p⟩ := (u _).mp a
    obtain ⟨Z,z⟩ := image_of_sub F (succ_scope hk hi)
    exact (M.laws.union_spec _ _).mpr ⟨Z,(read _).mpr ⟨i,hi,(map_at F p).symm ▸ b,z⟩,
      (z _).mpr ⟨i,(M.mem_succ _ _).mpr (.inr rfl),p⟩⟩
  have ne : ∃ c, M.mem c D := by
    obtain ⟨_,a,b⟩ := some
    obtain ⟨c,m,_⟩ := (M.laws.union_spec _ _).mp (cover _ a b)
    exact ⟨c,m⟩
  have dir (Z H) (hz : M.mem Z D) (hh : M.mem H D) : ∃ r, M.mem r D ∧ M.sub Z r ∧ M.sub H r := by
    obtain ⟨i,hi,_,z⟩ := (read _).mp hz
    obtain ⟨j,hj,_,h⟩ := (read _).mp hh
    have grow {i j} (hj : M.mem j k) (ij : M.mem i j) : M.sub (M.succ i) (M.succ j) :=
      fun _ p => (M.mem_succ _ _).mpr (.inl (succ_scope (ord_mem hk hj) ij _ p))
    rcases hk.2.2 i j hi hj with rfl|lt|gt
    · exact ⟨H,hh,image_mono (fun _ m => m) z h,fun _ m => m⟩
    · exact ⟨H,hh,image_mono (grow hj lt) z h,fun _ m => m⟩
    exact ⟨Z,hz,fun _ m => m,image_mono (grow hi gt) h z⟩
  have both {w} (a : Over M X w) (b : Over M Y w) : Over M (M.sUnion D) w :=
    fun _ _ _ _ _ _ e j k => cover _ (a _ _ _ _ _ _ e j k) (b _ _ _ _ _ _ e j k)
  obtain ⟨_,sx,lx⟩ := directed_support U hx ne dir (both ax bx)
  obtain ⟨_,sy,ly⟩ := directed_support U hy ne dir (both ay by')
  obtain ⟨Z,m,l,r⟩ := dir _ _ sx sy
  obtain ⟨i,hi,fm,p⟩ := (read _).mp m
  exact ⟨i,Z,hi,fm,p,support_mono l lx,support_mono r ly⟩

theorem shared_subalphabet (P : Branch M k W d f) (Q : Branch M k W e g)
    (hk : M.Ordinal k) (hi : M.mem i k) (hit : M.mem (M.app f i) Y)
    (u : Image M (M.succ i) f X) (v : Image M k g Y) :
    M.app f i = M.app g i ∧ M.sub X Y := by
  obtain ⟨j,hj,read⟩ := (v _).mp hit
  have eq := (map_at Q.graph read).symm
  have a := P.index_eq Q hi hj eq
  subst j
  refine ⟨eq,?_⟩
  intro z hz
  obtain ⟨b,s,bz⟩ := (u _).mp hz
  have bk := succ_scope hk hi _ s
  have same : M.app f b = M.app g b := by
    rcases (M.mem_succ _ _).mp s with lt|rfl
    · exact P.agree_earlier Q hk hi lt eq
    exact eq
  exact (v _).mpr ⟨b,bk,(same.symm.trans (map_at P.graph bz)) ▸ (Q.graph.2 _ bk).2⟩
end IU16410.DouchaMixed
