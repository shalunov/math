import IU324Upper
open IU16410 IU823FO Classical
open CE321 hiding space above
open IU322.Internal (hat space injection mem_hat mem_space roster_small roster_large)
noncomputable section
namespace IU324AD
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c x y z g F G J : M.obj} {f h : Γ → M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

variable {n w v r e u T K Q P i j : M.obj} {m k : N M}

theorem dsize (d : V A f) (e : V A h) :
    D A (fun t => Size M (f t) (h t)) := by
  unfold Size IU311Internal.On Distinct push
  ob

def Emb (M : Model.{u}) (a b : M.obj) := ∃ f, injection M f a b

theorem demb (d : V A f) (e : V A h) :
    D A (fun t => Emb M (f t) (h t)) := by
  unfold Emb injection IU322.Internal.On
  ob

theorem mkEmb {v : M.obj → M.obj} (hv : V (base M) v)
    (rng : ∀ x, M.mem x a → M.mem (v x) b)
    (inj : ∀ x y, M.mem x a → M.mem y a → v x = v y → x = y) : Emb M a b := by
  obtain ⟨f,hf,eq⟩ := IU311Internal.map_exists a hv
  refine ⟨f,hf,fun x hx => ?_,fun x y hx hy h => ?_⟩
  · rw [eq _ hx]; exact rng x hx
  · rw [eq _ hx,eq _ hy] at h; exact inj _ _ hx hy h

theorem Emb.comp (s : Emb M a b) (t : Emb M b c) : Emb M a c := by
  obtain ⟨g,_,r,i⟩ := s
  obtain ⟨f,_,u,j⟩ := t
  exact mkEmb ((V.const f).rd ((V.const g).rd (V.root M))) (fun x hx => u _ (r x hx))
    (fun x y hx hy e => i x y hx hy (j _ _ (r _ hx) (r _ hy) e))

theorem inclusion (s : M.sub a b) : Emb M a b := mkEmb (V.root M) s fun _ _ _ _ => id

theorem back (i : Distinct M a g) :
    ∃ f, IU311Internal.On M (push M g a) f ∧
    ∀ x, M.mem x a → read M f (read M g x) = x := by
  let v := fun y => pick M.empty fun x => M.mem x a ∧ read M g x = y
  have d : V (base M) v := by unfold v; apply V.pick <;> ob
  obtain ⟨f,hf,eq⟩ := IU311Internal.map_exists (push M g a) d
  exact ⟨f,hf,fun x hx => (eq _ (pushed g hx)).trans (pick_spec ⟨hx,rfl⟩
    fun y hy => i _ _ hy.1 hx hy.2)⟩

theorem Size.into (s : Size M n a) : Emb M n a := by
  obtain ⟨g,hg,di,rfl⟩ := s
  exact ⟨g,hg,fun _ h => pushed g h,di⟩

theorem Size.rev (s : Size M n a) : Size M a n := by
  obtain ⟨g,_,di,rfl⟩ := s
  obtain ⟨f,hf,k⟩ := back di
  refine ⟨f,hf,fun x y hx hy e => ?_,M.ext _ _ fun y => ?_⟩
  · obtain ⟨u,hu,rfl⟩ := (push_iff _ _ _).mp hx
    obtain ⟨v,hv,rfl⟩ := (push_iff _ _ _).mp hy
    rw [k _ hu,k _ hv] at e
    rw [e]
  rw [push_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (push_iff _ _ _).mp hx
    rwa [k _ hu]
  · exact fun h => ⟨_,pushed g h,(k _ h).symm⟩

theorem num_sub (h : m ≤ k) : M.sub m.v k.v := by
  intro x hx
  exact show (⟨x,IU311Internal.bounded_nat m x hx⟩ : N M) < k from tll hx h

theorem no_shrink (m : N M) : ¬ Emb M (S m).v m.v := by
  apply D.ind (r:=fun i => ¬ Emb M (S i).v i.v) _ _ _ m
  · repeat' first | with_reducible apply demb | objstep
  · rintro ⟨g,_,r,_⟩
    exact M.empty_spec _ (r _ (show M.mem (0 : N M).v (S 0 : N M).v from next _))
  intro i ih
  rintro ⟨f,_,r,d⟩
  let z := read M f (S i).v
  have last : M.mem (S i).v (S (S i)).v := next _
  have sb := num_sub (le_of_lt (next (S i)))
  have apart (x) (hx : M.mem x (S i).v) : read M f x ≠ z :=
    fun eq => ir (S i) (show M.mem (S i).v (S i).v from (d x _ (sb _ hx) last eq) ▸ hx)
  let v := fun x => if read M f x = i.v then z else read M f x
  apply ih
  refine mkEmb (v:=v) (by unfold v; ob) (fun x hx => ?_) (fun x y hx hy e => ?_)
  · unfold v
    split
    next h =>
      rcases (IU311Internal.mem_succ i _).mp (r _ last) with a|a
      · exact a
      · exact (apart x hx (h.trans a.symm)).elim
    next h => exact ((IU311Internal.mem_succ i _).mp (r _ (sb x hx))).resolve_right h
  · unfold v at e
    split at e <;> rename_i ex <;> split at e <;> rename_i ey
    · exact d _ _ (sb _ hx) (sb _ hy) (ex.trans ey.symm)
    · exact (apart y hy e.symm).elim
    · exact (apart x hx e).elim
    · exact d _ _ (sb _ hx) (sb _ hy) e

theorem emb_le (h : Emb M m.v k.v) : m ≤ k :=
  (total m k).resolve_right fun t => no_shrink k ((inclusion (num_sub (Sle.mpr t))).comp h)

theorem Size.mono (s : Size M m.v a) (t : Size M k.v b) (h : Emb M a b) : m ≤ k :=
  emb_le ((s.into.comp h).comp t.rev.into)

theorem Size.unique (s : Size M m.v a) (t : Size M k.v a) : m = k :=
  anti (s.mono t (inclusion (subrefl _))) (t.mono s (inclusion (subrefl _)))

theorem size_zero (M : Model.{u}) : Size M M.empty M.empty := by
  have s := size_range (M:=M) M.empty M.empty (fun _ _ h => (M.empty_spec _ h).elim)
  have e : push M M.empty M.empty = M.empty := M.ext _ _ fun y =>
    iff_of_false (fun h => by
      obtain ⟨x,hx,_⟩ := (push_iff _ _ _).mp h
      exact M.empty_spec _ hx) (M.empty_spec _)
  rwa [e] at s

theorem Size.more (s : Size M m.v a) (hx : ¬ M.mem x a) : Size M (S m).v (add M a x) := by
  obtain ⟨g,_,d,rfl⟩ := s
  let v := fun i => if i = m.v then x else read M g i
  obtain ⟨f,hf,k⟩ := IU311Internal.map_exists (S m).v (f:=v) (by unfold v; ob)
  have sub := num_sub (le_of_lt (next m))
  have old (i) (hi : M.mem i m.v) : read M f i = read M g i := by
    rw [k _ (sub i hi)]
    exact ite_eq_right fun (e : i = m.v) => ir m (show M.mem m.v m.v from e ▸ hi)
  have last : read M f m.v = x := (k _ (next m)).trans (ite_eq_left rfl)
  refine ⟨f,hf,fun i j hi hj e => ?_,M.ext _ _ fun y => ?_⟩
  · rcases (IU311Internal.mem_succ m i).mp hi with a|rfl <;>
      rcases (IU311Internal.mem_succ m j).mp hj with b|rfl
    · rw [old _ a,old _ b] at e; exact d _ _ a b e
    · rw [old _ a,last] at e; exact (hx ((push_iff _ _ _).mpr ⟨_,a,e.symm⟩)).elim
    · rw [last,old _ b] at e; exact (hx ((push_iff _ _ _).mpr ⟨_,b,e⟩)).elim
    · rfl
  rw [push_iff,mem_add]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases (IU311Internal.mem_succ m i).mp hi with a|rfl
    · exact .inl ((push_iff _ _ _).mpr ⟨_,a,old _ a⟩)
    · exact .inr last
  · rintro (h|rfl)
    · obtain ⟨i,hi,rfl⟩ := (push_iff _ _ _).mp h
      exact ⟨i,sub i hi,(old _ hi).symm⟩
    · exact ⟨_,next m,last.symm⟩

theorem numbered (s : Small M a) : ∃ n : N M, Size M n.v a := by
  apply inductionSet (p:=fun b => ∃ n : N M, Size M n.v b) _ s ⟨0,size_zero M⟩ _
  · repeat' first | with_reducible apply dsize | objstep
  intro b x _ _ h
  obtain ⟨n,t⟩ := h
  by_cases k : M.mem x b
  · have eq : add M b x = b := subeq (fun y hy => ((mem_add _ _ _).mp hy).elim id
      fun e => e.symm ▸ k) (addsub _ _)
    exact ⟨n,eq.symm ▸ t⟩
  · exact ⟨S n,t.more k⟩

theorem positive_size (s : Size M m.v a) (p : Pos M a) : (0 : N M) < m := by
  obtain ⟨g,_,_,rfl⟩ := s
  obtain ⟨x,hx⟩ := (pos_push _ _).mp p
  exact llt (zle ⟨x,IU311Internal.bounded_nat m _ hx⟩) hx

theorem map_size (s : Size M n a) (i : Distinct M a g) : Size M n (push M g a) := by
  obtain ⟨w,_,d,rfl⟩ := s
  have di : Distinct M n (liftTuple M g n w) := by
    intro x y hx hy e
    rw [lift_read _ _ hx,lift_read _ _ hy] at e
    exact d x y hx hy (i _ _ (pushed w hx) (pushed w hy) e)
  exact (unordered_eq g n w) ▸ (size_range _ _ di : Size M n (unordered M g n w))

theorem number_image {v : M.obj → M.obj} (s : Size M n a) (hv : V (base M) v)
    (inj : ∀ x y, M.mem x a → M.mem y a → v x = v y → x = y) : Size M n (img M a v) := by
  obtain ⟨f,_,e⟩ := IU311Internal.map_exists a hv
  have d : Distinct M a f := fun x y hx hy t => inj x y hx hy
    ((e _ hx).symm.trans (t.trans (e _ hy)))
  have eq : push M f a = img M a v := by
    apply M.ext
    intro y
    rw [push_iff,mem_img _ hv]
    exact exists_congr fun x => and_congr_right fun hx => by rw [e x hx]
  exact eq ▸ map_size s d

end IU324AD
