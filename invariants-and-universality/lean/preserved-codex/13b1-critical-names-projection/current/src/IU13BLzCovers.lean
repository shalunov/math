import IU13BLzSmall

/-! A countable collection of countable covers can enforce the truth of a
Borel test at a cluster point of the images of a linked family. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u


variable (M : ZFCModel.{u})

def Cover (o X c : M.obj) : Prop :=
  M.AtMost c o ∧ (∀ U, M.mem U c → M.sub U X) ∧ ∀ x, M.mem x X → ∃ U, M.mem U c ∧ M.mem x U

def Book (o X K : M.obj) : Prop :=
  M.AtMost K o ∧ ∀ c, M.mem c K → Cover M o X c

def Linked (X F : M.obj) : Prop :=
  (∃ D, M.mem D F) ∧ (∀ D, M.mem D F → M.sub D X) ∧
    ∀ D E, M.mem D F → M.mem E F → ∃ x, M.mem x D ∧ M.mem x E

def Hits (K F : M.obj) : Prop :=
  ∀ c, M.mem c K → ∃ D U, M.mem D F ∧ M.mem U c ∧ M.sub D U

def InverseAt (g x U : M.obj) : Prop := ∃ y, M.atPair g x y ∧ M.mem y U

def Cluster (t g F p : M.obj) : Prop :=
  ∀ D U, M.mem D F → M.mem U t → M.mem p U → ∃ x, M.mem x D ∧ InverseAt M g x U

def Detect (o X Y t g A K : M.obj) : Prop :=
  Book M o X K ∧ ∀ F p, Linked M X F → Hits M K F → M.mem p Y → Cluster M t g F p →
    ∃ D, M.mem D F ∧ ∀ x, M.mem x D → (InverseAt M g x A ↔ M.mem p A)

def Good (o X Y t g A : M.obj) : Prop := ∃ K, Detect M o X Y t g A K

theorem def_cover (o X c : Nat) :
    M.D (fun s => Cover M (s o) (s X) (s c)) := by unfold Cover; sets16410

theorem def_book (o X K : Nat) :
    M.D (fun s => Book M (s o) (s X) (s K)) := by
  unfold Book
  apply D.both
  · apply D.atMost
  apply D.every
  apply D.imp
  · apply D.atom
  apply def_cover

theorem def_link (X F : Nat) :
    M.D (fun s => Linked M (s X) (s F)) := by unfold Linked; int16410

theorem def_hits (K F : Nat) :
    M.D (fun s => Hits M (s K) (s F)) := by unfold Hits; int16410

theorem def_cluster (t g F p : Nat) :
    M.D (fun s => Cluster M (s t) (s g) (s F) (s p)) := by unfold Cluster InverseAt; int16410

theorem def_detect (o X Y t g A K : Nat) :
    M.D (fun s => Detect M (s o) (s X) (s Y) (s t) (s g) (s A) (s K)) := by
  unfold Detect
  apply D.both
  · apply def_book
  apply D.every
  apply D.every
  apply D.imp
  · apply def_link
  apply D.imp
  · apply def_hits
  apply D.imp
  · apply D.atom
  apply D.imp
  · apply def_cluster
  unfold InverseAt
  int16410

theorem def_good (o X Y t g A : Nat) :
    M.D (fun s => Good M (s o) (s X) (s Y) (s t) (s g) (s A)) := by
  unfold Good
  apply D.some
  apply def_detect

variable {M} {X Y t g A K J F : M.obj}

theorem inv_iff (hg : M.Map g X Y) {x : M.obj} (m : M.mem x X) :
    InverseAt M g x A ↔ M.mem (M.app g x) A :=
  ⟨fun ⟨_,h,k⟩ => (map_at hg h).symm ▸ k,fun h => ⟨_,(hg.2 _ m).2,h⟩⟩

theorem book_mem (h : Book M M.omega X K) : M.mem K (M.power (M.power (M.power X))) :=
  (M.laws.power_spec _ _).mpr fun _ m =>
    (M.laws.power_spec _ _).mpr fun _ n => (M.laws.power_spec _ _).mpr ((h.2 _ m).2.1 _ n)

theorem join_books (h : Book M M.omega X K) (j : Book M M.omega X J) :
    ∃ E, Book M M.omega X E ∧ M.sub K E ∧ M.sub J E := by
  obtain ⟨E,m,r⟩ := join_small h.1 j.1
  exact ⟨E,⟨m,fun c hc => ((r c).mp hc).elim (h.2 _) (j.2 _)⟩,
    fun _ a => (r _).mpr (.inl a),fun _ a => (r _).mpr (.inr a)⟩

theorem one_book (h : Cover M M.omega X K) : Book M M.omega X (M.singleton K) := by
  have e (a) (m : M.mem a (M.singleton K)) : a = K := ((M.laws.pair_spec _ _ _).mp m).elim id id
  exact ⟨small_one e,fun a m => (e a m).symm ▸ h⟩

theorem hits_one (h : Hits M (M.singleton K) F) :
    ∃ D U, M.mem D F ∧ M.mem U K ∧ M.sub D U :=
  h _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))

theorem hit_sub (h : Hits M K F) (j : M.sub J K) : Hits M J F := fun _ m => h _ (j _ m)

theorem inverse_set (g X A : M.obj) :
    ∃ V, M.sub V X ∧ ∀ x, M.mem x X → (M.mem x V ↔ InverseAt M g x A) := by
  obtain ⟨V,h⟩ := M.cut X (push g (M.env A))
    (fun a => ∃ y, M.atPair (a 1) (a 0) y ∧ M.mem y (a 2)) (by int16410)
  exact ⟨V,fun _ m => ((h _).mp m).1,fun x hx =>
    ⟨fun a => ((h x).mp a).2,fun m => (h x).mpr ⟨hx,m⟩⟩⟩

theorem difference (X A : M.obj) : ∃ V, ∀ x, M.mem x V ↔ M.mem x X ∧ ¬M.mem x A :=
  M.cut X (M.env A) (fun a => ¬M.mem (a 0) (a 1)) (by int16410)

end IU13B.ModelBT.Line.Lz
