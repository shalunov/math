import IU225Numbers
open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {A B : ListCode M} {f g : Fn M} {U d K : M.obj}

def Within (A : ListCode M) (w : M.obj) :=
  ∀ p : N M, Has A.dom p →
   (∀ i, i < A.len p → val M w (cp p i) < A.len p) ∧
   (∀ i j, i < A.len p → j < A.len p → val M w (cp p i) = val M w (cp p j) → i = j) ∧
   (∀ j, j < A.len p → ∃ i, i < A.len p ∧ val M w (cp p i) = j)
def act (M : Model.{u}) (w : M.obj) (x : N M) := cp (lo x) (val M w x)

theorem Within.perm (h : Within A U) : Perm A (act M U) := by
  refine ⟨graph_exists (by unfold act; fd),?_,fun _ _ => lo_cp _ _,?_,?_⟩
  · intro x hx
    apply (A.pos_pair _ _).mpr
    exact ⟨hx.2.1,by simpa only [hx.1] using (h _ hx.2.1).1 _ hx.2.2⟩
  · intro x y hx hy e
    obtain ⟨l,u⟩ := cp_inj e
    have b := hx.2.2
    rw [l] at b
    have m := hx.1
    rw [l] at m
    have v := (h _ hy.2.1).2.1 _ _ b hy.2.2 (by rw [m,hy.1,u])
    rw [v] at m
    exact m.symm.trans hy.1
  · intro y hy
    obtain ⟨i,hi,e⟩ := (h _ hy.2.1).2.2 _ hy.2.2
    exact ⟨_,(A.pos_pair _ _).mpr ⟨hy.2.1,hi⟩,by rw [act,lo_cp,e,hy.1]⟩

theorem Perm.within (h : Perm A g) : ∃ w, Within A w ∧ ∀ x, A.Pos x → act M w x = g x := by
  obtain ⟨r,hr⟩ := h.coded.repr
  obtain ⟨w,e⟩ := code (f:=fun i => hi (g i)) (by rw [hr]; fd)
  have same (x) (hx : A.Pos x) : act M w x = g x := by
    rw [act,e,← h.same _ hx]
    exact (h.maps _ hx).1
  refine ⟨w,fun p hp => ⟨?_,?_,?_⟩,same⟩
  · intro i i0
    have a := (A.pos_pair p i).mpr ⟨hp,i0⟩
    have b := h.maps _ a
    rw [← same _ a,act,lo_cp,A.pos_pair] at b
    exact b.2
  · intro i j i0 j0 k
    have a := (A.pos_pair p i).mpr ⟨hp,i0⟩
    have b := (A.pos_pair p j).mpr ⟨hp,j0⟩
    exact (cp_inj (h.inj _ _ a b (by rw [← same _ a,← same _ b,act,act,lo_cp,lo_cp,k]))).2
  · intro j hj
    obtain ⟨x,hx,k⟩ := h.onto _ ((A.pos_pair p j).mpr ⟨hp,hj⟩)
    rw [← same _ hx] at k
    obtain ⟨l,v⟩ := cp_inj k
    exact ⟨hi x,by rw [← l]; exact hx.2.2,by rw [← l,hx.1]; exact v⟩

/-- An actual action table on the position set, ignoring total extensions. -/
def Restricted (A : ListCode M) (s : M.obj) (g : Fn M) :=
  ∀ z, M.mem z s ↔ ∃ i, A.Pos i ∧ z = M.ordered i.v (g i).v

theorem restrict_exists (A : ListCode M) (h : Inside g) : ∃ s, Restricted A s g := by
  obtain ⟨r,rfl⟩ := h.repr
  obtain ⟨dom,e⟩ := sep (M:=M) M.omega (p:=fun x => A.Pos (asN M x)) (by wfo)
  obtain ⟨s,a⟩ := replace (M:=M) dom (f:=fun x => M.ordered x (val M r (asN M x)).v) (by fd)
  refine ⟨s,fun z => ?_⟩
  rw [a]
  constructor
  · rintro ⟨x,hx,k⟩
    obtain ⟨u,v⟩ := (e _).mp hx
    let i : N M := ⟨x,u⟩
    exact ⟨i,by simpa only [asN_v] using (show A.Pos (asN M i.v) from v),
      by simpa only [asN_v] using
        (show z = M.ordered i.v (val M r (asN M i.v)).v from k)⟩
  · rintro ⟨i,v,k⟩
    exact ⟨_,(e i.v).mpr ⟨i.ok,by rw [asN_v]; exact v⟩,by rwa [asN_v]⟩

theorem withinD {Γ : Type u} {C : Ctx M Γ} {r : Γ → M.obj} (A : ListCode M) (v : V C r) :
    D C (fun t => Within A (r t)) := by
  unfold Within Has ListCode.len; fd

theorem group_exists (A : ListCode M) :
    ∃ G, ∀ s : M.obj, M.mem s G ↔ ∃ g, Perm A g ∧ Restricted A s g := by
  obtain ⟨G,h⟩ := sep (M:=M) (M.power (pairSpace M M.omega M.omega))
    (p:=fun s => ∃ w, Within A w ∧ Restricted A s (act M w)) (by
      unfold Restricted act
      repeat' first | with_reducible apply withinD | wstep)
  refine ⟨G,fun s => ?_⟩
  rw [h]
  constructor
  · rintro ⟨_,w,v,u⟩; exact ⟨_,v.perm,u⟩
  rintro ⟨g,v,u⟩
  refine ⟨(M.power_spec _ _).mpr ?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := (u _).mp hz
    exact pairMem i.ok (g i).ok
  obtain ⟨w,k,l⟩ := v.within
  refine ⟨w,k,fun z => ?_⟩
  rw [u]
  exact exists_congr fun i => and_congr_right fun hi => by rw [l i hi]

theorem Match.restriction (h : Match A B U d) :
    ∃ u graph : M.obj, M.sub u M.omega ∧ (∀ x : N M, Has u x ↔ Has U x) ∧
      ∀ z, M.mem z graph ↔ ∃ i : N M, Has U i ∧ z = M.ordered i.v (val M d i).v := by
  obtain ⟨u,k⟩ := sep (M:=M) M.omega (p:=fun x => M.mem x U) (by fd)
  obtain ⟨r,l⟩ := restrict_exists A (g:=val M d) (graph_exists (by fd))
  obtain ⟨s,e⟩ := sep (M:=M) r (p:=fun z =>
    ∃ i : N M, Has U i ∧ z = M.ordered i.v (val M d i).v) (by unfold Has; fd)
  refine ⟨u,s,fun x hx => ((k x).mp hx).1,fun x => (k x.v).trans (and_iff_right x.ok),?_⟩
  intro z; rw [e]
  exact ⟨And.right,fun v => ⟨(l _).mpr (by obtain ⟨i,hi,w⟩ := v; exact ⟨_,h.sub i hi,w⟩),v⟩⟩

theorem residual_code (B : ListCode M) (K old : M.obj)
    (hk : ∀ y : N M, Has K y → B.Pos y) :
    Coded (fun r => ∃ h, Perm B h ∧ (∀ y, Has K y → h y = y) ∧
      ∀ y, B.Pos y → ¬ Has K y → sample B r y = get old (h y)) := by
    apply coded
    let P := fun z : M.obj => ∃ w, Within B w ∧ (∀ y, Has K y → act M w y = y) ∧
      ∀ y, B.Pos y → ¬ Has K y → sample B (view M z) y = get old (act M w y)
    have a : D (base M) P := by
      unfold P act Has
      repeat' first | with_reducible apply withinD | with_reducible apply sampleV | wstep
    apply a.congr
    intro z
    constructor
    · rintro ⟨w,u,l,e⟩; exact ⟨_,u.perm,l,e⟩
    rintro ⟨g,u,l,e⟩
    obtain ⟨w,v,k⟩ := u.within
    exact ⟨w,v,fun y hy => (k _ (hk y hy)).trans (l y hy),
      fun y hy n => by rw [k _ hy]; exact e y hy n⟩

end IU225
