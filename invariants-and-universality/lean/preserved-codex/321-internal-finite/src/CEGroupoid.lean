import CEArbitrary
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {T u K P r s : M.obj} {i j k : Tag M T u}
def Qtab (M : Model.{u}) (T K : M.obj) :=
  graph M (keys M T) fun a => quot M (snd M a) (read M K a)
def Jtab (M : Model.{u}) (T K : M.obj) :=
  graph M (keys M T) fun a => qmeet M (snd M a) (read M K a)
def Gtab (M : Model.{u}) (T K : M.obj) :=
  graph M (keys M T) fun a => graph M (snd M a) (fiber M (snd M a) (read M K a))
def Itab (M : Model.{u}) (T K P : M.obj) :=
  M.sUnion (img M (prod M (keys M T) (keys M T)) fun z =>
    img M (cut M (relationsBound M) fun r => M.atPair P z r) fun r =>
      M.ordered z (induced M (snd M (fst M z)) (snd M (snd M z))
        (read M K (fst M z)) (read M K (snd M z)) r))
def cls (K : M.obj) (i : Tag M T u) := fiber M i.X.car (kern M K i)
def space (K : M.obj) (i : Tag M T u) := quot M i.X.car (kern M K i)
def isoCode (K : M.obj) (i j : Tag M T u) (r : M.obj) :=
  induced M i.X.car j.X.car (kern M K i) (kern M K j) r
theorem qtab (K : M.obj) (i : Tag M T u) :
    kern M (Qtab M T K) i = space K i := by
  rw [kern,Qtab,read_graph (by pf) (keymem i)]; simp only [name,token,snd_ord,space,kern]
theorem jtab (K : M.obj) (i : Tag M T u) :
    kern M (Jtab M T K) i = qmeet M i.X.car (kern M K i) := by
  rw [kern,Jtab,read_graph (by unfold qmeet; pf) (keymem i)]; simp only [name,token,snd_ord,kern]
theorem gtab (K : M.obj) (i : Tag M T u) :
    kern M (Gtab M T K) i = graph M i.X.car (cls K i) := by
  rw [kern,Gtab,read_graph (by pf) (keymem i)]; simp only [name,token,snd_ord,cls,kern]

variable (B : Book M T u K P)
include B
theorem Book.itab :
    allowed M (Itab M T K P) i j s ↔ ∃ r, allowed M P i j r ∧ s = isoCode K i j r := by
  let z := M.ordered (name i) (name j)
  let R := fun x => cut M (relationsBound M) fun r => M.atPair P x r
  let H := fun x r => M.ordered x (induced M (snd M (fst M x)) (snd M (snd M x))
        (read M K (fst M x)) (read M K (snd M x)) r)
  have d : V (base M) (fun x => img M (R x) (H x)) := by
    unfold R H induced rel; pf
  have d' (x) : V (base M) (H x) := by unfold H induced rel; pf
  have dz : D (base M) (fun r => M.atPair P z r) := by ob
  have eq (r) : H z r = M.ordered z (isoCode K i j r) := by
    simp only [H,z,name,token,fst_ord,snd_ord,isoCode,kern]
  unfold allowed Itab Sets.atPair
  rw [M.union_spec]
  constructor
  · rintro ⟨x,h,l⟩
    obtain ⟨y,_,rfl⟩ := (mem_img _ d _).mp h
    obtain ⟨r,hr,g⟩ := (mem_img _ (d' y) _).mp l
    obtain ⟨k,_⟩ := op_inj (M:=M) g
    change z = y at k; subst y
    rw [eq] at g
    exact ⟨r,((mem_cut _ dz _).mp hr).2,(op_inj (M:=M) g).2⟩
  · rintro ⟨r,h,rfl⟩
    have t := (at_prod _ _ _ _).mpr ⟨keymem i,keymem j⟩
    exact ⟨_,(mem_img _ d _).mpr ⟨z,t,rfl⟩,(mem_img _ (d' z) _).mpr
      ⟨r,(mem_cut _ dz _).mpr ⟨relmem (B.link h),h⟩,(eq r).symm⟩⟩

theorem Book.point (e : allowed M P i j r) (hx : M.mem x i.X.car) (hy : M.mem y j.X.car) :
    M.atPair (isoCode K i j r) (cls K i x) (cls K j y) ↔ M.atPair r x y :=
  (B.link e).inducedAt (B.kernel i) (B.kernel j) (B.sat e) hx hy

theorem Book.extIso (e : allowed M P i j r) (ty : M.sub s (prod M (space K i) (space K j)))
    (point : ∀ x y, M.mem x i.X.car → M.mem y j.X.car →
      (M.atPair s (cls K i x) (cls K j y) ↔ M.atPair r x y)) : s = isoCode K i j r := by
  apply M.ext; intro z
  by_cases hz : M.mem z (prod M (space K i) (space K j))
  · obtain ⟨a,b,ha,hb,rfl⟩ := (mem_prod _ _ _).mp hz
    obtain ⟨x,hx,rfl⟩ := (mem_quot _ _ _).mp ha
    obtain ⟨y,hy,rfl⟩ := (mem_quot _ _ _).mp hb
    exact (point x y hx hy).trans (B.point e hx hy).symm
  · exact iff_of_false (fun h => hz (ty _ h)) (fun h => hz ((B.iso e).typed _ h))

theorem Book.idGraph (i : Tag M T u) :
    diag M (space K i) = isoCode K i i (kern M K i) := by
  apply B.extIso (s:=diag M (space K i)) (B.id i) (rel_sub _ _ (by ob))
  intro x y hx _
  unfold space cls
  rw [at_diag,and_iff_right ((mem_quot _ _ _).mpr ⟨x,hx,rfl⟩)]
  exact (B.kernel i).same hx
theorem Book.inverseGraph (p : allowed M P i j r) :
    flip M (space K i) (space K j) (isoCode K i j r) =
      isoCode K j i (flip M i.X.car j.X.car r) := by
  apply B.extIso (B.inv p) (rel_sub _ _ (by ob))
  intro x y hx hy
  unfold space cls; rw [(B.link p).flipAt,at_rel _ _ _ _ (by ob),and_iff_right ((mem_quot _ _ _).mpr ⟨x,hx,rfl⟩),
    and_iff_right ((mem_quot _ _ _).mpr ⟨y,hy,rfl⟩)]
  exact B.point p hy hx

theorem Book.composeGraph (p : allowed M P i j r) (q : allowed M P j k s) :
    mul M (space K i) (space K k) (isoCode K i j r) (isoCode K j k s) =
      isoCode K i k (mul M i.X.car k.X.car r s) := by
  apply B.extIso (B.comp p q) (rel_sub _ _ (by ob))
  intro x y hx hy
  unfold space cls; rw [(B.link p).mulAt (B.link q),at_rel _ _ _ _ (by ob),and_iff_right ((mem_quot _ _ _).mpr ⟨x,hx,rfl⟩),
    and_iff_right ((mem_quot _ _ _).mpr ⟨y,hy,rfl⟩)]
  constructor
  · rintro ⟨z,l,m⟩
    obtain ⟨w,hw,rfl⟩ := (mem_quot _ _ _).mp ((B.iso p).ends l).2
    exact ⟨w,(B.point p hx hw).mp l,(B.point q hw hy).mp m⟩
  · rintro ⟨z,l,m⟩
    have hz := ((B.link p).at l).2
    exact ⟨_,(B.point p hx hz).mpr l,(B.point q hz hy).mpr m⟩

theorem Book.system : System M T u (Qtab M T K) (Jtab M T K) (Gtab M T K) (Itab M T K P) := by
  constructor
  · intro i; rw [qtab,jtab,gtab]; exact canonicalPresentation (B.kernel i)
  · intro i j s h; obtain ⟨r,k,rfl⟩ := B.itab.mp h
    rw [qtab,qtab,jtab,jtab]; exact B.iso k
  · intro i; rw [qtab]; exact B.itab.mpr ⟨_,B.id i,B.idGraph i⟩
  · intro i j s h; obtain ⟨r,k,rfl⟩ := B.itab.mp h
    rw [qtab,qtab]; exact B.itab.mpr ⟨_,B.inv k,B.inverseGraph k⟩
  · intro i j k a b h l
    obtain ⟨r,p,rfl⟩ := B.itab.mp h; obtain ⟨s,q,rfl⟩ := B.itab.mp l
    rw [qtab,qtab]; exact B.itab.mpr ⟨_,B.comp p q,B.composeGraph p q⟩

theorem Book.original {w v : M.obj} (p : Presents i.X w) (q : Presents j.X v) :
    OriginalRule M (Gtab M T K) (Itab M T K P) i j w v ↔
      ∃ r, allowed M P i j r ∧ Rule i.X j.X (kern M K i) (kern M K j) r w v := by
  have l (z : Real M) : read M (kern M (Gtab M T K) i) (col M i.X.n.v w z.v) =
      cls K i (col M i.X.n.v w z.v) := by
    rw [gtab]; apply read_graph (by unfold cls; pf)
    exact p.2 ▸ (in_shape _ _).2.2.2 _ z.sub
  have m (z : Real M) : read M (kern M (Gtab M T K) j) (col M j.X.n.v v z.v) =
      cls K j (col M j.X.n.v v z.v) := by
    rw [gtab]; apply read_graph (by unfold cls; pf)
    exact q.2 ▸ (in_shape _ _).2.2.2 _ z.sub
  constructor
  · rintro ⟨s,h,g⟩; obtain ⟨r,k,rfl⟩ := B.itab.mp h
    refine ⟨r,k,fun z hz => ?_⟩
    have t := g ⟨z,hz⟩; rw [l,m] at t; exact t
  · rintro ⟨r,k,g⟩; refine ⟨_,B.itab.mpr ⟨r,k,rfl⟩,fun z => ?_⟩
    rw [l,m]; exact g _ z.sub
end CE321
