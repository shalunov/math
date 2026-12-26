import IU851Host
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

theorem typed {g : M.obj} {D R : M.obj → Prop} (h : IU845.Graph g D R)
    {x y : M.obj} (a : IU845.At g x y) : D x ∧ R y ∧ read M g x = y := by
  obtain ⟨i,j,di,rj,e⟩ := h.1 _ ((edge845 _ _ _).mp a)
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) ((op845 _ _ _).mp e)
  obtain ⟨v,hv,u⟩ := h.2 x di
  exact ⟨di,rj,pick_spec (p:=M.atPair g x) ((edge845 _ _ _).mp a)
    (fun z hz => (u z ((edge845 _ _ _).mpr hz)).trans (u y a).symm)⟩

theorem at_read {g : M.obj} {D R : M.obj → Prop} (h : IU845.Graph g D R)
    {x : M.obj} (dx : D x) : IU845.At g x (read M g x) := by
  obtain ⟨v,hv,_⟩ := h.2 x dx
  rwa [(typed h hv).2.2]

theorem exact_graph {g : M.obj} {D R : M.obj → Prop} :
    IU845.Graph g D R ↔
      (∀ t, M.mem t g ↔ ∃ a, D a ∧ t = M.ordered a (read M g a)) ∧
      (∀ a, D a → R (read M g a)) := by
  constructor
  · intro h
    refine ⟨fun t => ?_,fun a d => (typed h (at_read h d)).2.1⟩
    constructor
    · intro u
      obtain ⟨a,b,d,_,o⟩ := h.1 t u
      exact ⟨a,d,by rw [(typed h (x:=a) (y:=b) ⟨_,u,o⟩).2.2]; exact (op845 _ _ _).mp o⟩
    · rintro ⟨a,d,rfl⟩
      exact (edge845 _ _ _).mp (at_read h d)
  · rintro ⟨h,r⟩
    constructor
    · intro t u
      obtain ⟨a,d,e⟩ := (h t).mp u
      exact ⟨a,_,d,r a d,(op845 _ _ _).mpr e⟩
    intro a d
    refine ⟨_,(edge845 g a (read M g a)).mpr ((h _).mpr ⟨a,d,rfl⟩),?_⟩
    intro b t
    obtain ⟨x,_,e⟩ := (h _).mp ((edge845 _ _ _).mp t)
    obtain ⟨rfl,v⟩ := op_inj (M:=M) e
    exact v

theorem maps {X Y f : M.obj} : IU845.MapOn X Y f ↔ Into M X Y f := exact_graph

theorem preimage {q Y : M.obj} (s : Surjection M Y q) (A S : M.obj) :
    IU845.Pre (C M) q A S ↔ S = pre M q A := by
  have k (x : M.obj) (hx : M.mem x (C M)) :
      (∃ y, IU845.At q x y ∧ M.mem y A) ↔ M.mem (read M q x) A := by
    have g := maps.mpr s.1
    exact ⟨fun ⟨_,e,u⟩ => (typed g e).2.2.symm ▸ u,fun u => ⟨_,at_read g hx,u⟩⟩
  constructor
  · intro h
    exact M.ext _ _ fun x => (h x).trans
      ((and_congr_right (k x)).trans (mem_pre _ _ _).symm)
  · rintro rfl x
    exact (mem_pre _ _ _).trans (and_congr_right fun a => (k x a).symm)

theorem quotient {q Y : M.obj} (s : Surjection M Y q) (c : CountableFibres M Y q) :
    IU845.QuotientMap M.omega (C M) Y q := by
  have g := maps.mpr s.1
  refine ⟨g,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := s.2 _ hy
    exact ⟨x,at_read g hx⟩
  intro y hy
  obtain ⟨f,a,i⟩ := c y hy
  have b := maps.mpr a
  have e : (fun x => IU845.E x (C M) ∧ IU845.At q x y) =
      (fun x => M.mem x (fibre M q y)) := by
    funext x; apply propext
    apply Iff.trans _ (mem_fibre q y x).symm
    exact and_congr_right fun hx => ⟨fun h => (typed g h).2.2,by
      intro h; rw [←h]; exact at_read g hx⟩
  refine ⟨f,by rw [e]; exact b,?_⟩
  intro x z k u v
  exact i _ _ (typed b u).1 (typed b v).1 ((typed b u).2.2.trans (typed b v).2.2.symm)

theorem ultrafilter {Y W : M.obj} (h : Ultra M Y W) : IU845.UF Y W := by
  refine ⟨fun A a => (M.power_spec _ _).mp (h.typed A a),h.top,?_,h.up,?_,?_⟩
  · intro A a e
    have z := M.ext A M.empty (fun x => iff_of_false (e x) (M.empty_spec x))
    exact h.bottom (z ▸ a)
  · intro A B D a b d
    have e := M.ext D (meet M A B) fun x => (d x).trans (mem_meet _ _ _).symm
    exact e.symm ▸ h.inter _ _ a b
  intro A D a d
  constructor
  · intro l u
    obtain ⟨y,p,q⟩ := choices h l u
    exact ((d y).mp p).2 q
  · intro n
    have e := M.ext D (compl M Y A) fun x => (d x).trans (mem_compl _ _ _).symm
    exact e.symm ▸ (h.decide _ a).resolve_left n

theorem relations (Y H : M.obj) : IU845.Relation (C M) Y H ↔ Rel M Y H := by
  simp only [IU845.Relation,Rel,mem845,op845]

theorem rows (Y W H r : M.obj) :
    IU845.InRows Y W H r ↔ M.mem (row M Y H r) W := by
  have e (y : M.obj) := (mem_row (M:=M) Y H r y).trans
    (and_congr_right fun _ => (edge845 H r y).symm)
  constructor
  · rintro ⟨A,d,l⟩
    have h := M.ext A (row M Y H r) fun y => (d y).trans (e y).symm
    exact h ▸ l
  · exact fun l => ⟨_,e,l⟩

end IU851.Join
