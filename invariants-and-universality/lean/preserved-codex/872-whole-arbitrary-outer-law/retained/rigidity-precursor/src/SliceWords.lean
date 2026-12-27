import SlicePrice
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {n k l x y w v c d t B O : V}
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000

def SliceWord (M : Ops V) (n w c : V) :=
  M.Sub w n ∧ M.IsFun c n M.two ∧
    ∀ i, M.E i n → (M.E i w ↔ M.App c i (M.succ M.zero))

def SliceBank (O n w : V) :=
  M.Sub w n ∧ ∀ t, M.E t h.tape →
    (∀ i, M.E i n → (M.E i w ↔ M.App t i (M.succ M.zero))) → M.E t O

include h

theorem slice_word_unique (a : SliceWord M n w c) (b : SliceWord M n w d) : c = d := by
  apply h.fun_ext a.2.1 b.2.1
  intro i hi u cu
  obtain ⟨j,hj,dj,_⟩ := b.2.1.2 _ hi
  have e := (a.2.2 _ hi).symm.trans (b.2.2 _ hi)
  rcases h.coin_case (h.app_mem a.2.1 cu).2 with rfl|rfl
  · rcases h.coin_case hj with rfl|rfl
    · exact dj
    · exact (h.succ_ne_zero (h.app_unique a.2.1 (e.mpr dj) cu)).elim
  · exact e.mp cu

theorem slice_set_unique (a : SliceWord M n w c) (b : SliceWord M n v c) : w = v :=
  h.ext fun i => ⟨fun hi => (b.2.2 i (a.1 _ hi)).mpr ((a.2.2 i (a.1 _ hi)).mp hi),
    fun hi => (a.2.2 i (b.1 _ hi)).mpr ((b.2.2 i (b.1 _ hi)).mp hi)⟩

theorem slice_word_of_set (sub : M.Sub w n) : ∃ c, SliceWord M n w c := by
  let t := fun i b => (M.E i w ∧ b = M.succ M.zero) ∨ (¬ M.E i w ∧ b = M.zero)
  obtain ⟨c,f,e⟩ := h.function n M.two t (by unfold t; zf_form) (by
    intro i _
    by_cases p : M.E i w
    · exact ⟨_,h.one_bit,.inl ⟨p,rfl⟩,fun _ _ q => (q.resolve_right (fun a => a.1 p)).2⟩
    · exact ⟨_,h.zero_bit,.inr ⟨p,rfl⟩,fun _ _ q => (q.resolve_left (fun a => p a.1)).2⟩)
  refine ⟨c,sub,f,fun i hi =>
    ⟨fun p => (e _ _).mpr ⟨hi,h.one_bit,.inl ⟨p,rfl⟩⟩,fun p => ?_⟩⟩
  exact (((e _ _).mp p).2.2.resolve_right (fun a => h.succ_ne_zero a.2)).1

theorem slice_set_of_word (fc : M.IsFun c n M.two) : ∃ w, SliceWord M n w c := by
  obtain ⟨w,e⟩ := h.sep n (fun i => M.App c i (M.succ M.zero)) (by zf_form)
  exact ⟨w,fun _ a => ((e _).mp a).1,fc,fun _ hi => (e _).trans (and_iff_right hi)⟩

theorem slice_word_room (n : V) : Room M (h.space n M.two) (M.pow n) := by
  apply h.room_rel (fun c w => SliceWord M n w c) (by unfold SliceWord Sub IsFun; zf_form)
  · intro c hc
    obtain ⟨w,a⟩ := h.slice_set_of_word (h.space_iff.mp hc)
    exact ⟨w,h.pow.mpr a.1,a,fun _ _ b => h.slice_set_unique b a⟩
  · exact fun _ _ _ _ _ a b => h.slice_word_unique a b

theorem slice_extends (a : SliceWord M n w c) (ht : M.E t h.tape) (ct : M.Sub c t) :
    ∀ i, M.E i n → (M.E i w ↔ M.App t i (M.succ M.zero)) := by
  intro i hi
  rw [a.2.2 i hi]
  refine ⟨fun v => ct _ v,fun u => ?_⟩
  obtain ⟨j,_,cj,_⟩ := a.2.1.2 _ hi
  exact h.app_unique (h.space_iff.mp ht) (show M.App t i j from ct _ cj) u ▸ cj

theorem slice_caps (cap : h.PrefixCap k h.tape O) (hk : M.E k M.N) (hl : M.E l M.N)
    (hn : M.E n M.N) (sum : M.AddTrace k l n) :
    ∃ A f, (∀ w, M.E w A ↔ h.SliceBank O n w) ∧ M.Injects f A (M.pow l) := by
  obtain ⟨A,ea⟩ := h.sep (M.pow n) (fun w => h.SliceBank O n w)
    (by unfold SliceBank Sub; zf_form)
  have a (w) : M.E w A ↔ h.SliceBank O n w :=
    (ea _).trans ⟨And.right,fun p => ⟨h.pow.mpr p.1,p⟩⟩
  obtain ⟨B,eb⟩ := h.sep (h.space n M.two)
    (fun c => ∀ t, M.E t h.tape → M.Sub c t → M.E t O) (by unfold Sub; zf_form)
  have price := cap.2.2 n hn B (fun c => (eb _).trans (and_congr_left fun _ => h.space_iff))
  have r : Room M A B := by
    apply h.room_rel (SliceWord M n) (by unfold SliceWord Sub IsFun; zf_form)
    · intro w hw
      have p := (a w).mp hw
      obtain ⟨c,u⟩ := h.slice_word_of_set p.1
      exact ⟨c,(eb _).mpr ⟨h.space_iff.mpr u.2.1,fun t ht ct =>
        p.2 _ ht (h.slice_extends u ht ct)⟩,u,fun _ _ v => h.slice_word_unique v u⟩
    · exact fun _ _ _ _ _ u v => h.slice_set_unique u v
  obtain ⟨f,inj⟩ := h.room_join r (h.room_join (h.slice_price hk hl sum price) (h.slice_word_room l))
  exact ⟨A,f,a,inj⟩

theorem slice_cover (cap : h.PrefixCap k h.tape O) (ht : M.E t O) :
    ∃ n w, M.E n M.N ∧ h.SliceBank O n w ∧
      ∀ i, M.E i n → (M.E i w ↔ M.App t i (M.succ M.zero)) := by
  obtain ⟨n,c,hn,fc,ct,all⟩ := cap.2.1 _ ht
  obtain ⟨w,a⟩ := h.slice_set_of_word fc
  refine ⟨n,w,hn,⟨a.1,?_⟩,h.slice_extends a (cap.1 _ ht) ct⟩
  intro u hu agree
  obtain ⟨d,fd,du⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp hu)
  obtain ⟨v,b⟩ := h.slice_set_of_word fd
  have same : SliceWord M n w d := ⟨a.1,fd,fun i hi =>
    (agree i hi).trans ((h.slice_extends b hu du i hi).symm.trans (b.2.2 i hi))⟩
  exact all _ hu (h.slice_word_unique same a ▸ du)

theorem slice_code (O : V) : ∃ Z, ∀ n w, M.App Z n w ↔ M.E n M.N ∧ h.SliceBank O n w := by
  obtain ⟨Z,_,e⟩ := h.graph M.N (M.pow M.N) (h.SliceBank O) (by unfold SliceBank Sub; zf_form)
  refine ⟨Z,fun n w => (e _ _).trans ?_⟩
  exact ⟨fun v => ⟨v.1,v.2.2⟩,fun v =>
    ⟨v.1,h.pow.mpr (fun i hi => (h.nat_props v.1).1 _ (v.2.1 _ hi)),v.2⟩⟩
end IU872.ZF.Ops.Model
