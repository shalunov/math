import IU13BDyCluster

/-! Closed sets and the image of a closed tape set under a continuous map to the internal line. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

def Closed (M : ZFCModel.{u}) (X t D : M.obj) :=
  M.sub D X ∧ ∃ U, M.mem U t ∧ ∀ x, M.mem x U ↔ M.mem x X ∧ ¬ M.mem x D

theorem closed_borel (b' : Generated M I r B) (h : Closed M I r D) : M.mem D B := by
  obtain ⟨s,U,m,d⟩ := h
  obtain ⟨V,n,e⟩ := b'.sigma.compl _ (b'.opens _ m)
  have eq : V = D := M.laws.ext _ _ fun x => (e _).trans
    ⟨fun p => Classical.byContradiction fun no => p.2 ((d _).mpr ⟨p.1,no⟩),
     fun p => ⟨s _ p,fun q => ((d _).mp q).2 p⟩⟩
  exact eq ▸ n

theorem closed_of_local (_l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : M.sub K L.X)
    (h : ∀ x, M.mem x L.X → ¬ M.mem x K → ∃ U, M.mem U t ∧ M.mem x U ∧ Miss M U K) :
    Closed M L.X t K := by
  obtain ⟨U,p'⟩ := difference (M := M) L.X K
  refine ⟨s,U,(top _).mpr ⟨fun _ m => ((p' _).mp m).1,?_⟩,p'⟩
  intro x hx
  obtain ⟨mx,nx⟩ := (p' _).mp hx
  obtain ⟨W,m,n,e⟩ := h _ mx nx
  obtain ⟨a,b,ha,hb,a',b',g'⟩ := ((top _).mp m).2 _ n
  exact ⟨a,b,ha,hb,a',b',fun y my j' k' => (p' _).mpr ⟨my,e _ (g' y my j' k')⟩⟩

theorem split_lt (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (h : L.lt x y) : ∃ U V, M.mem U t ∧ M.mem V t ∧ M.mem x U ∧ M.mem y V ∧ Miss M U V := by
  obtain ⟨mx,my⟩ := less l h
  obtain ⟨a,ha,m⟩ := (neighbors l mx).1
  obtain ⟨b,hb,n⟩ := (neighbors l my).2
  obtain ⟨c,k,k',_⟩ := midpoint l h
  have mc := (less l k).2
  obtain ⟨U,u',p'⟩ := int_open l top ha mc
  obtain ⟨V,v',q'⟩ := int_open l top mc hb
  exact ⟨U,V,u',v',(p' _).mpr ⟨mx,m,k⟩,(q' _).mpr ⟨my,k',n⟩,fun _ h' e =>
    not_back l ((p' _).mp h').2.2 (.inr ((q' _).mp e).2.1)⟩

theorem split (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (mx : M.mem x L.X) (my : M.mem y L.X) (ne : x ≠ y) :
    ∃ U V, M.mem U t ∧ M.mem V t ∧ M.mem x U ∧ M.mem y V ∧ Miss M U V := by
  rcases l.total _ _ mx my with h|h|h
  · exact (ne h).elim
  · exact split_lt l top h
  obtain ⟨V,U,v',u',n,m,d⟩ := split_lt l top h
  exact ⟨U,V,u',v',m,n,fun _ a' b' => d _ b' a'⟩

def Image (M : ZFCModel.{u}) (f K D : M.obj) :=
  ∀ y, M.mem y D ↔ ∃ x, M.mem x K ∧ M.app f x = y

theorem image (m : M.Map f Y Z) (s : M.sub K Y) : ∃ D, Image M f K D := by
  obtain ⟨D,p'⟩ := M.cut Z (push K (M.env f))
    (fun t => ∃ x, M.mem x (t 1) ∧ M.atPair (t 2) x (t 0)) (by int16410)
  refine ⟨D,fun y => (p' _).trans ?_⟩
  constructor
  · rintro ⟨_,x,k,e⟩
    exact ⟨x,k,map_at m e⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(m.2 _ (s _ hx)).1,x,hx,(m.2 _ (s _ hx)).2⟩

theorem local_tape (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (h : Cont M (M.power M.omega) T Y r f)
    (hx : real M x) (hv : M.mem V r) (m : M.mem (M.app f x) V) :
    ∃ i, M.mem i M.omega ∧ ∀ y, real M y → same M i x y → M.mem (M.app f y) V := by
  obtain ⟨U,u',e⟩ := h.2 _ hv
  obtain ⟨i,n,z⟩ := ((ct _).mp u').2 _ ((e _).mpr ⟨hx,m⟩)
  exact ⟨i,n,fun _ my w => ((e _).mp (z _ my w)).2⟩

theorem image_closed (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (m : Cont M (M.power M.omega) T L.X t f)
    (h : Closed M (M.power M.omega) T K) (d : Image M f K D) :
    Closed M L.X t D := by
  refine closed_of_local l top ?_ ?_
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (d _).mp hy
    exact (m.1.2 _ (h.1 _ hx)).1
  intro y my no
  apply Classical.byContradiction
  intro bad
  obtain ⟨F,e⟩ := M.cut (M.power K) (push t (push y (push K (M.env f))))
    (fun a => ∃ U, M.mem U (a 1) ∧ M.mem (a 2) U ∧
      ∀ x, M.mem x (a 0) ↔ M.mem x (a 3) ∧ InverseAt M (a 4) x U)
    (by unfold InverseAt; int16410)
  have q' (E) : M.mem E F ↔ ∃ U, M.mem U t ∧ M.mem y U ∧
      ∀ x, M.mem x E ↔ M.mem x K ∧ M.mem (M.app f x) U := by
    rw [e,M.laws.power_spec]
    have conv (U) : (∀ x, M.mem x E ↔ M.mem x K ∧ InverseAt M f x U) ↔
        (∀ x, M.mem x E ↔ M.mem x K ∧ M.mem (M.app f x) U) :=
      forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun hx => inv_iff m.1 (h.1 _ hx))
    exact ⟨fun ⟨_,U,k,z,w⟩ => ⟨U,k,z,(conv _).mp w⟩,
      fun ⟨U,k,z,w⟩ => ⟨fun _ a' => ((w _).mp a').1,U,k,z,(conv _).mpr w⟩⟩
  have obtain_set (U) (k : M.mem U t) (z : M.mem y U) :
      ∃ E, M.mem E F ∧ ∀ x, M.mem x E ↔ M.mem x K ∧ M.mem (M.app f x) U := by
    obtain ⟨V,p'⟩ := pre_set m.1 U
    obtain ⟨E,k'⟩ := Intervals.part (M := M) K V
    have w (x) := (k' x).trans (and_congr_right fun hx => (p' x).trans
      ⟨And.right,fun n => ⟨h.1 _ hx,n⟩⟩)
    exact ⟨E,(q' _).mpr ⟨U,k,z,w⟩,w⟩
  have dir : Directed M F := by
    constructor
    · intro E he
      obtain ⟨U,k,z,w⟩ := (q' _).mp he
      apply Classical.byContradiction
      intro nh
      refine bad ⟨U,k,z,?_⟩
      intro a' n p'
      obtain ⟨x,hx,rfl⟩ := (d _).mp p'
      exact nh ⟨x,(w _).mpr ⟨hx,n⟩⟩
    · intro A C ha hc
      obtain ⟨U,k,z,w⟩ := (q' _).mp ha
      obtain ⟨V,k',z',w'⟩ := (q' _).mp hc
      obtain ⟨W,l',j',p',r'⟩ := both_open l top k k' z z'
      obtain ⟨E,he,t'⟩ := obtain_set W l' j'
      exact ⟨E,he,fun _ a' => (w _).mpr ((t' _).mp a' |>.imp_right (p' _)),
        fun _ a' => (w' _).mpr ((t' _).mp a' |>.imp_right (r' _))⟩
  obtain ⟨x,hx,w⟩ := cluster dir
  have kx : M.mem x K := by
    apply Classical.byContradiction
    intro nx
    obtain ⟨U,hU,o⟩ := h.2
    obtain ⟨i,hi,z⟩ := ((ct _).mp hU).2 _ ((o _).mpr ⟨hx,nx⟩)
    obtain ⟨E,he,t'⟩ := obtain_set _ (full_open l top) my
    obtain ⟨a,ha,j'⟩ := w _ hi E he
    have ka := ((t' _).mp ha).1
    exact ((o _).mp (z _ (h.1 _ ka) j')).2 ka
  obtain ⟨U,V,k,k',z,z',miss⟩ := split l top my (m.1.2 _ hx).1
    (fun eq => no ((d _).mpr ⟨x,kx,eq.symm⟩))
  obtain ⟨i,hi,p'⟩ := local_tape ct m hx k' z'
  obtain ⟨E,he,t'⟩ := obtain_set _ k z
  obtain ⟨a,ha,j'⟩ := w _ hi E he
  obtain ⟨ka,n⟩ := (t' _).mp ha
  exact miss _ n (p' _ (h.1 _ ka) j')

end IU13B.ModelBT.Line.Dyad
