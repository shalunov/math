import IU323Stream
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

theorem realExt (ha : M.mem a (C M)) (hb : M.mem b (C M))
    (h : ∀ i : N M, M.mem i.v a ↔ M.mem i.v b) : a = b :=
  congrArg Real.v (Real.by_mem (r:=⟨a,(M.power_spec _ _).mp ha⟩)
    (s:=⟨b,(M.power_spec _ _).mp hb⟩) h)
theorem numC (n : N M) : M.mem n.v (C M) := by
  apply (M.power_spec _ _).mpr
  have h : ∀ j : N M, ∀ y, M.mem y j.v → M.mem y M.omega := by
    apply D.ind
    · fo
    · exact fun y hy => (M.empty_spec _ hy).elim
    · intro j ih y hy
      change M.mem y (M.sUnion (M.pair j.v (M.pair j.v j.v))) at hy
      rcases memUn.mp hy with h|h
      · exact ih _ h
      · rcases (M.pair_spec _ _ _).mp h with rfl|rfl <;> exact j.ok
  exact h n

def zip (M : Model.{u}) (a b : M.obj) :=
  cut M M.omega fun z => (hi (asN M z) = 0 ∧ M.mem (lo (asN M z)).v a) ∨
    (hi (asN M z) = 1 ∧ M.mem (lo (asN M z)).v b)
theorem vzip (d : V A f) (e : V A g) : V A (fun x => zip M (f x) (g x)) := by
  unfold zip; apply vcut (V.const _); fd

theorem zipC (a b : M.obj) : M.mem (zip M a b) (C M) := by
  apply (M.power_spec _ _).mpr
  intro x hx
  unfold zip at hx
  rw [cut_spec _ (by fd)] at hx
  exact hx.1

theorem zipL (a b : M.obj) (i : N M) : M.mem (cp i 0).v (zip M a b) ↔ M.mem i.v a := by
  rw [zip,cut_spec _ (by fd),and_iff_right (cp i 0).ok,asN_v,lo_cp,hi_cp]
  simp [Ne.symm nz]
theorem zipR (a b : M.obj) (i : N M) : M.mem (cp i 1).v (zip M a b) ↔ M.mem i.v b := by
  rw [zip,cut_spec _ (by fd),and_iff_right (cp i 1).ok,asN_v,lo_cp,hi_cp]
  simp [nz]

theorem zip_inj {d : M.obj} (ha : M.mem a (C M)) (hb : M.mem b (C M))
    (hc : M.mem c (C M)) (hd : M.mem d (C M))
    (h : zip M a b = zip M c d) : a = c ∧ b = d := by
  exact ⟨realExt ha hc fun i => by rw [← zipL a b i,h,zipL],
         realExt hb hd fun i => by rw [← zipR a b i,h,zipR]⟩

theorem uncountable (M : Model.{u}) : ¬ Count M (C M) := by
  rintro ⟨s,h⟩
  obtain ⟨b,hb⟩ := sep (M:=M) M.omega (p:=fun z => ¬ M.mem z (read M s z)) (by fo)
  have hC : M.mem b (C M) := (M.power_spec _ _).mpr fun z hz => ((hb z).mp hz).1
  obtain ⟨i,hi⟩ := h _ hC
  have e := hb i.v
  rw [hi,and_iff_right i.ok] at e
  exact (iff_not_self e)

theorem Count.pull (h : Count M b) (i : Emb M a b) : Count M a := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,_,into,inj⟩ := i
  apply counted (F:=fun z => pick M.empty (fun x => M.mem x a ∧ read M t x = read M s z))
    (by apply V.pick (V.const _); fo)
  intro x hx
  obtain ⟨j,hj⟩ := hs _ (into _ hx)
  exact ⟨j,pick_spec (p:=fun y => M.mem y a ∧ read M t y = read M s j.v)
    ⟨hx,hj.symm⟩ (fun y hy => inj _ _ hy.1 hx (hy.2.trans hj))⟩

theorem fresh (h : Count M a) :
    ∃ r, M.mem r (C M) ∧ ∀ x, ¬ M.mem (zip M r x) a := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨r,hr⟩ := sep (M:=M) M.omega
    (p:=fun z => ¬ M.mem (cp (asN M z) 0).v (read M s z)) (by fd)
  refine ⟨r,(M.power_spec _ _).mpr fun z hz => ((hr z).mp hz).1,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := hs _ hx
  have e := hr i.v
  rw [hi,and_iff_right i.ok,asN_v,zipL] at e
  exact iff_not_self e

def pushSet (M : Model.{u}) (r a : M.obj) := cut M (C M) fun z =>
  ∃ x, M.mem x a ∧ z = zip M r x
theorem vpush (d : V A f) (e : V A g) : V A (fun x => pushSet M (f x) (g x)) := by
  unfold pushSet; apply vcut (V.const _)
  repeat' first | with_reducible apply vzip | fo1

theorem memPush (r : M.obj) : M.mem b (pushSet M r a) ↔ ∃ x, M.mem x a ∧ b = zip M r x := by
  rw [pushSet,cut_spec _ (by repeat' first | with_reducible apply vzip | fo1)]
  exact ⟨And.right,fun e => ⟨by obtain ⟨x,_,rfl⟩ := e; exact zipC _ _,e⟩⟩

theorem pushed (r : M.obj) (h : Count M a) : Small M (pushSet M r a) := by
  constructor
  · intro z hz; obtain ⟨x,_,rfl⟩ := (memPush _).mp hz; exact zipC _ _
  · obtain ⟨s,hs⟩ := h
    apply counted (F:=fun z => zip M r (read M s z)) (by apply vzip <;> fo)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (memPush _).mp hz
    obtain ⟨i,rfl⟩ := hs x hx
    exact ⟨i,rfl⟩

theorem push_inj (hr : M.mem c (C M)) (ha : Small M a) (hb : Small M b)
    (e : pushSet M c a = pushSet M c b) : a = b := by
  have inc {s t : M.obj} (hs : Small M s) (ht : Small M t)
      (el : pushSet M c s = pushSet M c t) : M.sub s t := by
    intro z hz
    have h := (memPush c (b:=zip M c z)).mpr ⟨_,hz,rfl⟩
    rw [el] at h
    obtain ⟨x,hx,k⟩ := (memPush c).mp h
    exact (zip_inj hr (hs.1 _ hz) hr (ht.1 _ hx) k).2.symm ▸ hx
  exact M.ext _ _ fun z => ⟨inc ha hb e z,inc hb ha e.symm z⟩

theorem pushLarge (hr : M.mem c (C M)) (ha : Large M a) : Large M (pushSet M c a) := by
  obtain ⟨s,hs,injs⟩ := stream ha.1.2 ha.2
  refine ⟨pushed c ha.1.2,infiniteOf (F:=fun z => zip M c (read M s z))
    (by apply vzip <;> fo) (fun i => (memPush _).mpr ⟨_,hs i,rfl⟩) ?_⟩
  exact fun i j e => injs i j (zip_inj hr (ha.1.1 _ (hs i)) hr (ha.1.1 _ (hs j)) e).2

end IU323
