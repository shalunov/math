import IU13BNativeOmegaRankUnion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

structure PackedTrack (M : ZFCModel.{0}) where
  n : M.obj
  l : M.obj
  r : M.obj
  z : M.obj
  a : M.obj
  x : M.obj
  g : M.obj

def PackedTrack.code (p : PackedTrack M) := PackNode M p.n p.l p.r p.z p.a p.x p.g

theorem PackedTrack.code_inj {p q : PackedTrack M} (h : p.code = q.code) : p = q := by
  rcases p with ⟨n,l,r,z,a,x,g⟩
  rcases q with ⟨n',l',r',z',a',x',g'⟩
  unfold PackedTrack.code PackNode at h
  obtain ⟨j,k⟩ := ordered_inj (M := M) h
  obtain ⟨u,v⟩ := ordered_inj (M := M) j
  obtain ⟨rfl,b⟩ := ordered_inj (M := M) u
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) b
  obtain ⟨_,v⟩ := ordered_inj (M := M) v
  obtain ⟨_,rfl⟩ := ordered_inj (M := M) v
  obtain ⟨rfl,k⟩ := ordered_inj (M := M) k
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
  rfl

def PackedTrack.ok (κ : M.obj) (p : PackedTrack M) :=
  M.mem p.n M.omega ∧ M.sub p.l p.n ∧ M.sub p.r p.n ∧ M.sub p.z p.n ∧
    M.sub p.a p.n ∧ M.sub p.x p.n ∧ M.Map p.g p.n κ

def PackedTrack.next (p q : PackedTrack M) :=
  q.n = M.succ p.n ∧ BitsAt M q.l p.n p.l ∧ BitsAt M q.r p.n p.r ∧
  BitsAt M q.z p.n p.z ∧ BitsAt M q.a p.n p.a ∧ BitsAt M q.x p.n p.x ∧ M.sub p.g q.g

def PackedTracks (M : ZFCModel.{0}) (κ T : M.obj) :=
  ∀ s, M.mem s T → ∃ p : PackedTrack M, s = p.code ∧ p.ok κ

/-- The actual typed ordinal/read product supplies the required full
finite ordinal map for each packed node. -/
theorem packed_tracks {π κ F d Y R U V C T : M.obj}
    (ru : RankedTree M F d κ U) (rv : SectionReadTree M F d Y R V)
    (cv : CorrespondingProduct M U V C) (t : PackedGameTree M π C T) : PackedTracks M κ T := by
  intro s hs
  obtain ⟨n,l,r,z,a,x,g,eq,hn,hl,hr,hz,_,hc⟩ := (t s).mp hs
  obtain ⟨n',p',g',a',e,rank,read⟩ := (cv _).mp hc
  obtain ⟨j,k⟩ := ordered_inj (M := M) e
  obtain ⟨rfl,h⟩ := ordered_inj (M := M) j
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
  obtain ⟨_,h⟩ := ordered_inj (M := M) k
  obtain ⟨_,rfl⟩ := ordered_inj (M := M) h
  have rm : RankedNode M F d κ n x g := by
    obtain ⟨n',x',g',h,e⟩ := (ru _).mp rank
    obtain ⟨rfl,k⟩ := ordered_inj (M := M) h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
    exact e
  have sm : M.sub a n := by
    obtain ⟨n',x',a',h,e⟩ := (rv _).mp read
    obtain ⟨rfl,k⟩ := ordered_inj (M := M) h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
    exact e.2.1
  exact ⟨⟨n,l,r,z,a,x,g⟩,eq,hn,hl,hr,hz,sm,rm.2.1,rm.2.2.2.1⟩

/-- Common displayed real prefixes on identical internal levels. The
two underlying ranked tape prefixes need not agree. -/
def SynchronizedNode (M : ZFCModel.{0}) (T U s : M.obj) :=
  ∃ p q : PackedTrack M, M.mem p.code T ∧ M.mem q.code U ∧
    s = M.ordered p.code q.code ∧ p.n = q.n ∧ p.l = q.l ∧ p.r = q.r

theorem pack_node_definable (M : ZFCModel.{0}) (s n l r z a x g : Nat) :
    M.D (fun i => i s = PackNode M (i n) (i l) (i r) (i z) (i a) (i x) (i g)) := by
  have d : M.D (fun i => ∃ xg xa nxg nxa zx rz lrz,
    xg = M.ordered (i x) (i g) ∧ xa = M.ordered (i x) (i a) ∧
    nxg = M.ordered (i n) xg ∧ nxa = M.ordered (i n) xa ∧
    zx = M.ordered nxg nxa ∧ rz = M.ordered (i r) (i z) ∧
    lrz = M.ordered (i l) rz ∧ i s = M.ordered zx lrz) := by sets16410
  apply d.congr
  intro i
  exact ⟨by rintro ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩; exact h,
    fun h => ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩⟩

theorem actual_synchronized_tree (M : ZFCModel.{0}) (T U : M.obj) :
    ∃ H, ∀ s, M.mem s H ↔ SynchronizedNode M T U s := by
  obtain ⟨P,pp⟩ := M.cartesian T U
  obtain ⟨H,h⟩ := M.cut P (push T (M.env U))
    (fun s => ∃ n l r z a x g Z A X G b c, b = PackNode M n l r z a x g ∧
      c = PackNode M n l r Z A X G ∧ s 0 = M.ordered b c ∧
      M.mem b (s 1) ∧ M.mem c (s 2))
    (by repeat first | apply pack_node_definable | apply D.some | apply D.both; all_goals sets16410)
  refine ⟨H,fun s => (h s).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,n,l,r,z,a,x,g,Z,A,X,G,b,c,rfl,rfl,rfl,bt,cu⟩
    exact ⟨⟨n,l,r,z,a,x,g⟩,⟨n,l,r,Z,A,X,G⟩,bt,cu,rfl,rfl,rfl,rfl⟩
  · rintro ⟨⟨n,l,r,z,a,x,g⟩,⟨n',l',r',Z,A,X,G⟩,bt,cu,rfl,h,i,j⟩
    change n = n' at h
    change l = l' at i
    change r = r' at j
    obtain rfl := h
    obtain rfl := i
    obtain rfl := j
    exact ⟨(pp _).mpr ⟨_,_,bt,cu,rfl⟩,n,l,r,z,a,x,g,Z,A,X,G,_,_,rfl,rfl,rfl,bt,cu⟩

end IU13B1.NativeProjection

