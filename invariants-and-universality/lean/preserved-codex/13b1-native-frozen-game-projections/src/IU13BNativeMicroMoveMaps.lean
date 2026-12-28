import IU13BNativeMicroRounds
import IU13BRankAgreement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel

namespace IU13B.ModelBT.Wadge
variable {M : ZFCModel.{0}}

/-- Actual internal maps for the three consecutive addresses of every round. -/
structure MicroLayout (M : ZFCModel.{0}) (d a b : M.obj) : Prop where
  blocks : MicroRounds M d
  one : M.Map a M.omega M.omega
  two : M.Map b M.omega M.omega
  one_eq : ∀ i, M.mem i M.omega → M.app a i = M.succ (M.app d i)
  two_eq : ∀ i, M.mem i M.omega → M.app b i = M.succ (M.succ (M.app d i))

theorem micro_layout (M : ZFCModel.{0}) : ∃ d a b, MicroLayout M d a b := by
  obtain ⟨d,hd⟩ := micro_rounds M
  have sn := M.laws.infinity.1.2
  obtain ⟨S,s⟩ := M.relate M.omega M.omega (M.env d)
    (fun v => ∃ x, M.atPair (v 2) (v 0) x ∧ v 1 = M.succ x) (by sets16410)
  obtain ⟨a,ma,qa⟩ := select s (fun i hi =>
    ⟨_,sn _ (hd.1.2 _ hi).1,_,(hd.1.2 _ hi).2,rfl⟩)
  obtain ⟨T,t⟩ := M.relate M.omega M.omega (M.env a)
    (fun v => ∃ x, M.atPair (v 2) (v 0) x ∧ v 1 = M.succ x) (by sets16410)
  obtain ⟨b,mb,qb⟩ := select t (fun i hi =>
    ⟨_,sn _ (ma.2 _ hi).1,_,(ma.2 _ hi).2,rfl⟩)
  have eqA (i : M.obj) (hi : M.mem i M.omega) : M.app a i = M.succ (M.app d i) := by
    obtain ⟨_,h,e⟩ := qa i hi
    exact e.trans (congrArg M.succ (map_at hd.1 h).symm)
  refine ⟨d,a,b,hd,ma,mb,eqA,?_⟩
  intro i hi
  obtain ⟨_,h,e⟩ := qb i hi
  exact e.trans (congrArg M.succ ((map_at ma h).symm.trans (eqA i hi)))

inductive MicroTape | first | second | third

universe u

def MicroTape.pick {α : Type u} (s : MicroTape) (d a b : α) : α :=
  match s with | .first => d | .second => a | .third => b

variable {d a b f i k x e u v y P D : M.obj}

theorem MicroLayout.slot_map (h : MicroLayout M d a b) (s : MicroTape) :
    M.Map (s.pick d a b) M.omega M.omega := by
  cases s
  · exact h.blocks.1
  · exact h.one
  · exact h.two

theorem MicroLayout.slot (h : MicroLayout M d a b) (s : MicroTape) (hi : M.mem i M.omega) :
    MicroSlot M d i (M.app (s.pick d a b) i) := by
  cases s
  · exact .inl rfl
  · exact .inr (.inl (h.one_eq _ hi))
  · exact .inr (.inr (h.two_eq _ hi))

theorem MicroLayout.address_eq (h : MicroLayout M d a b) {i j : M.obj} {s t : MicroTape}
    (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (e : M.app (s.pick d a b) i = M.app (t.pick d a b) j) :
    i = j ∧ s = t := by
  have ij := h.blocks.slot_same_round hi hj (h.slot s hi) (e.symm ▸ h.slot t hj)
  subst j
  have r₀ : M.mem (M.app d i) (M.app a i) := by
    rw [h.one_eq _ hi]
    exact (M.mem_succ _ _).mpr (.inr rfl)
  have r₁ : M.mem (M.app d i) (M.app b i) := by
    rw [h.two_eq _ hi]
    exact (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))
  have r₂ : M.mem (M.app a i) (M.app b i) := by
    rw [h.one_eq _ hi,h.two_eq _ hi]
    exact (M.mem_succ _ _).mpr (.inr rfl)
  refine ⟨rfl,?_⟩
  cases s <;> cases t <;> first | rfl |
    exact (not_self M _ (e ▸ r₀)).elim | exact (not_self M _ (e.symm ▸ r₀)).elim |
    exact (not_self M _ (e ▸ r₁)).elim | exact (not_self M _ (e.symm ▸ r₁)).elim |
    exact (not_self M _ (e ▸ r₂)).elim | exact (not_self M _ (e.symm ▸ r₂)).elim

def SlotImage (M : ZFCModel.{0}) (f x k : M.obj) : Prop :=
  ∃ i, M.mem i x ∧ M.atPair f i k

def SlotPreimage (M : ZFCModel.{0}) (f x i : M.obj) : Prop :=
  ∃ k, M.atPair f i k ∧ M.mem k x

def MicroPush (M : ZFCModel.{0}) (f x y : M.obj) : Prop :=
  ∀ k, M.mem k M.omega → (M.mem k y ↔ SlotImage M f x k)

def MicroPull (M : ZFCModel.{0}) (f y x : M.obj) : Prop :=
  ∀ i, M.mem i M.omega → (M.mem i x ↔ SlotPreimage M f y i)

def MicroPack (M : ZFCModel.{0}) (d a b e u v y : M.obj) : Prop :=
  ∀ k, M.mem k M.omega →
    (M.mem k y ↔ SlotImage M d e k ∨ SlotImage M a u k ∨ SlotImage M b v k)

theorem micro_push_map (M : ZFCModel.{0}) (f : M.obj) :
    ∃ g, M.Map g (M.power M.omega) (M.power M.omega) ∧
      ∀ x, real M x → MicroPush M f x (M.app g x) := by
  obtain ⟨R,r⟩ := M.relate (M.power M.omega) (M.power M.omega)
    (push f (M.env M.omega))
    (fun s => ∀ k, M.mem k (s 3) → (M.mem k (s 1) ↔ SlotImage M (s 2) (s 0) k))
    (by unfold SlotImage; int16410)
  change M.Rel (M.power M.omega) (M.power M.omega) R (MicroPush M f) at r
  exact select r (fun x _ => by
    obtain ⟨y,h⟩ := M.cut M.omega (push f (M.env x))
      (fun s => SlotImage M (s 1) (s 2) (s 0)) (by unfold SlotImage; int16410)
    refine ⟨y,(M.laws.power_spec _ _).mpr (fun _ z => ((h _).mp z).1),?_⟩
    intro k hk
    rw [h]
    exact and_iff_right hk)

theorem micro_pull_map (M : ZFCModel.{0}) (f : M.obj) :
    ∃ g, M.Map g (M.power M.omega) (M.power M.omega) ∧
      ∀ y, real M y → MicroPull M f y (M.app g y) := by
  obtain ⟨R,r⟩ := M.relate (M.power M.omega) (M.power M.omega)
    (push f (M.env M.omega))
    (fun s => ∀ i, M.mem i (s 3) → (M.mem i (s 1) ↔ SlotPreimage M (s 2) (s 0) i))
    (by unfold SlotPreimage; int16410)
  change M.Rel (M.power M.omega) (M.power M.omega) R (MicroPull M f) at r
  exact select r (fun y _ => by
    obtain ⟨x,h⟩ := M.cut M.omega (push f (M.env y))
      (fun s => SlotPreimage M (s 1) (s 2) (s 0)) (by unfold SlotPreimage; int16410)
    refine ⟨x,(M.laws.power_spec _ _).mpr (fun _ z => ((h _).mp z).1),?_⟩
    intro i hi
    rw [h]
    exact and_iff_right hi)

def PackedTriple (M : ZFCModel.{0}) (d a b t y : M.obj) : Prop :=
  ∃ e u v q, q = M.ordered u v ∧ t = M.ordered e q ∧ MicroPack M d a b e u v y

theorem micro_pack_map (pp : M.Product (M.power M.omega) (M.power M.omega) P)
    (dd : M.Product (M.power M.omega) P D) (d a b : M.obj) :
    ∃ g, M.Map g D (M.power M.omega) ∧
      ∀ e u v, real M e → real M u → real M v →
        MicroPack M d a b e u v (M.app g (M.ordered e (M.ordered u v))) := by
  obtain ⟨R,r⟩ := M.relate D (M.power M.omega) (push d (push a (push b (M.env M.omega))))
    (fun s => ∃ e u v q, q = M.ordered u v ∧ s 0 = M.ordered e q ∧
      ∀ k, M.mem k (s 5) → (M.mem k (s 1) ↔ SlotImage M (s 2) e k ∨
        SlotImage M (s 3) u k ∨ SlotImage M (s 4) v k)) (by unfold SlotImage; int16410)
  change M.Rel D (M.power M.omega) R (PackedTriple M d a b) at r
  obtain ⟨g,mg,hg⟩ := select r (by
    intro t ht
    obtain ⟨e,q,_,hq,rfl⟩ := (dd _).mp ht
    obtain ⟨u,v,_,_,rfl⟩ := (pp _).mp hq
    obtain ⟨y,h⟩ := M.cut M.omega (push d (push a (push b (push e (push u (M.env v))))))
      (fun s => SlotImage M (s 1) (s 4) (s 0) ∨ SlotImage M (s 2) (s 5) (s 0) ∨
        SlotImage M (s 3) (s 6) (s 0)) (by unfold SlotImage; int16410)
    refine ⟨y,(M.laws.power_spec _ _).mpr (fun _ z => ((h _).mp z).1),
      e,u,v,_,rfl,rfl,?_⟩
    intro k hk
    rw [h]
    exact and_iff_right hk)
  refine ⟨g,mg,?_⟩
  intro e u v he hu hv
  obtain ⟨e',u',v',q,rfl,eq,k⟩ := hg _ ((dd _).mpr ⟨e,_,he,(pp _).mpr ⟨u,v,hu,hv,rfl⟩,rfl⟩)
  obtain ⟨rfl,eq'⟩ := ordered_inj (M := M) eq
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq'
  exact k

theorem slotImage_apply (hf : M.Map f M.omega M.omega) (hx : real M x) :
    SlotImage M f x k ↔ ∃ i, M.mem i M.omega ∧ M.mem i x ∧ k = M.app f i := by
  constructor
  · rintro ⟨i,ix,ik⟩
    exact ⟨i,(M.laws.power_spec _ _).mp hx _ ix,ix,(map_at hf ik).symm⟩
  · rintro ⟨i,hi,ix,rfl⟩
    exact ⟨i,ix,(hf.2 _ hi).2⟩

theorem slotPreimage_apply (hf : M.Map f M.omega M.omega) (hi : M.mem i M.omega) :
    SlotPreimage M f y i ↔ M.mem (M.app f i) y := by
  constructor
  · rintro ⟨k,ik,ky⟩
    exact (map_at hf ik) ▸ ky
  · exact fun z => ⟨_,(hf.2 _ hi).2,z⟩

theorem micro_pack_read (h : MicroLayout M d a b) (p : MicroPack M d a b e u v y)
    (he : real M e) (hu : real M u) (hv : real M v) (s : MicroTape)
    (hi : M.mem i M.omega) :
    M.mem (M.app (s.pick d a b) i) y ↔ M.mem i (s.pick e u v) := by
  rw [p _ ((h.slot_map s).2 _ hi).1,slotImage_apply h.blocks.1 he,
    slotImage_apply h.one hu,slotImage_apply h.two hv]
  constructor
  · rintro (⟨j,hj,pj,eq⟩|⟨j,hj,pj,eq⟩|⟨j,hj,pj,eq⟩)
    · obtain ⟨rfl,rfl⟩ := h.address_eq (s := s) (t := .first) hi hj eq
      exact pj
    · obtain ⟨rfl,rfl⟩ := h.address_eq (s := s) (t := .second) hi hj eq
      exact pj
    · obtain ⟨rfl,rfl⟩ := h.address_eq (s := s) (t := .third) hi hj eq
      exact pj
  · cases s
    · intro z; exact .inl ⟨i,hi,z,rfl⟩
    · intro z; exact .inr (.inl ⟨i,hi,z,rfl⟩)
    · intro z; exact .inr (.inr ⟨i,hi,z,rfl⟩)

theorem micro_push_root_read (h : MicroLayout M d a b) (p : MicroPush M d x y)
    (hx : real M x) (hi : M.mem i M.omega) :
    M.mem (M.app d i) y ↔ M.mem i x := by
  rw [p _ (h.blocks.1.2 _ hi).1,slotImage_apply h.blocks.1 hx]
  constructor
  · rintro ⟨j,hj,pj,eq⟩
    have eq' := (h.address_eq (s := .first) (t := .first) hi hj eq).1
    exact eq'.symm ▸ pj
  · intro z
    exact ⟨i,hi,z,rfl⟩

theorem micro_pack_prefix {e' u' v' y' : M.obj} (h : MicroLayout M d a b)
    (p : MicroPack M d a b e u v y) (q : MicroPack M d a b e' u' v' y')
    (he : real M e) (hu : real M u) (hv : real M v)
    (he' : real M e') (hu' : real M u') (hv' : real M v')
    (hi : M.mem i M.omega) (se : same M i e e') (su : same M i u u') (sv : same M i v v') :
    same M (M.app d i) y y' := by
  intro k hk
  have wk := M.omega_ord.1 _ (h.blocks.1.2 _ hi).1 _ hk
  obtain ⟨j,hj,s⟩ := h.blocks.2.2.2.2 _ wk
  have early := (h.blocks.slot_before_root_iff hj hi s).mp hk
  rcases s with rfl|rfl|rfl
  · exact (micro_pack_read h p he hu hv .first hj).trans
      ((se _ early).trans (micro_pack_read h q he' hu' hv' .first hj).symm)
  · rw [← h.one_eq _ hj]
    exact (micro_pack_read h p he hu hv .second hj).trans
      ((su _ early).trans (micro_pack_read h q he' hu' hv' .second hj).symm)
  · rw [← h.two_eq _ hj]
    exact (micro_pack_read h p he hu hv .third hj).trans
      ((sv _ early).trans (micro_pack_read h q he' hu' hv' .third hj).symm)

theorem micro_push_prefix {x' y' : M.obj} (h : MicroLayout M d a b)
    (p : MicroPush M d x y) (q : MicroPush M d x' y')
    (hx : real M x) (hx' : real M x') (hi : M.mem i M.omega)
    (s : MicroSlot M d i k) (px : same M (M.succ i) x x') :
    same M (M.succ k) y y' := by
  intro j hj
  have wj := M.omega_ord.1 _ (M.laws.infinity.1.2 _ (h.blocks.slot_mem hi s)) _ hj
  rw [p _ wj,q _ wj,slotImage_apply h.blocks.1 hx,slotImage_apply h.blocks.1 hx']
  constructor
  · rintro ⟨n,hn,z,rfl⟩
    exact ⟨n,hn,(px _ ((h.blocks.root_before_slot_succ_iff hn hi s).mp hj)).mp z,rfl⟩
  · rintro ⟨n,hn,z,rfl⟩
    exact ⟨n,hn,(px _ ((h.blocks.root_before_slot_succ_iff hn hi s).mp hj)).mpr z,rfl⟩

end IU13B.ModelBT.Wadge
