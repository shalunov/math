import IU882Interleave
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {X Y Z f g : M.obj}

theorem at_read {F : M.obj → M.obj} (h : GraphOn M X g F)
    {x} (hx : M.mem x X) : read M g x = F x := by
  apply pick_spec (p:=M.atPair g x) ((h _).mpr ⟨_,hx,rfl⟩)
  intro y e
  obtain ⟨z,_,a⟩ := (h _).mp e
  obtain ⟨rfl,rfl⟩ := op_inj a
  rfl

theorem realize (X Y : M.obj) (F : M.obj → M.obj) (d : V (base M) F)
    (ht : ∀ x, M.mem x X → M.mem (F x) Y) :
    ∃ g, Maps M X Y g ∧ ∀ x, M.mem x X → read M g x = F x := by
  obtain ⟨g,e⟩ := replace X ((V.root M).ord d)
  have h : GraphOn M X g F := e
  refine ⟨g,⟨fun z => (e z).trans ⟨?_,?_⟩,fun x hx => ?_⟩,fun _ => at_read h⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,by rw [at_read h hx]⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,by rw [at_read h hx]⟩
  · rw [at_read h hx]; exact ht _ hx

theorem compose (hf : Maps M X Y f) (hg : Maps M Y Z g) :
    ∃ p, Maps M X Z p ∧ ∀ x, M.mem x X → read M p x = read M g (read M f x) :=
  realize X Z _ ((V.const g).rd ((V.const f).rd (V.root _)))
    fun x h => hg.2 _ (hf.2 x h)

def blank (M : Model.{u}) : Real M := ⟨M.empty,fun _ h => (M.empty_spec _ h).elim⟩

/-- Total left inverse by unique preimage on the range, fixed default off it. -/
theorem extend_inverse (h : Maps M X Y f) (j : inj M X f) {p} (hp : M.mem p X) :
    ∃ g, Maps M Y X g ∧ (∀ x, M.mem x X → read M g (read M f x) = x) ∧
      (∀ y, M.mem y Y → (¬ ∃ x, M.mem x X ∧ read M f x = y) → read M g y = p) := by
  let R := fun y x => M.mem x X ∧ read M f x = y
  let F := fun y => pick p (R y)
  have d : V (base M) F := by
    apply V.pick (r:=R) (V.const _)
    unfold R
    iq
  have k (y) : M.mem (F y) X := by
    rcases (pick_iff p (R y) (F y)).mp rfl with t|t
    · exact t.1.1
    · rw [t.1]; exact hp
  obtain ⟨g,hg,e⟩ := realize Y X F d (fun y _ => k y)
  refine ⟨g,hg,fun x hx => ?_,fun y hy hy' => ?_⟩
  · rw [e _ (h.2 x hx)]
    exact pick_spec (p:=R (read M f x)) ⟨hx,rfl⟩ (fun z hz => j z x hz.1 hx hz.2)
  · rw [e _ hy]
    exact ((pick_iff p (R y) (F y)).mp rfl).elim
      (fun t => (hy' ⟨_,t.1⟩).elim) And.left

theorem identify :
    ∃ f g, Maps M (Three M) (Q M) f ∧ Maps M (Q M) (Three M) g ∧
      (∀ a b c : Real M, read M f (triple M (cls a) (cls b) (cls c)) = pack a b c) ∧
      (∀ q, M.mem q (Q M) → read M f (read M g q) = q) ∧
      (∀ t, M.mem t (Three M) → read M g (read M f t) = t) := by
  obtain ⟨g,hg,e⟩ := realize (Q M) (Three M) (unpack M) (vUnpack (V.root _)) (by
    intro q hq
    obtain ⟨a,b,c,rfl⟩ := pack_onto hq
    exact (three_spec _).mpr ⟨a,b,c,unpack_pack _ _ _⟩)
  have j : inj M (Q M) g := by
    intro x y hx hy u
    rw [e _ hx,e _ hy] at u
    obtain ⟨a,b,c,rfl⟩ := pack_onto hx
    obtain ⟨i,k,l,rfl⟩ := pack_onto hy
    rw [unpack_pack,unpack_pack] at u
    exact (pack_eq _ _ _ _ _ _).mpr u
  obtain ⟨f,hf,left,_⟩ := extend_inverse hg j ((q_spec _).mpr ⟨blank M,rfl⟩)
  have eq (a b c : Real M) : read M f (triple M (cls a) (cls b) (cls c)) = pack a b c := by
    have mem : M.mem (pack a b c) (Q M) := (q_spec _).mpr ⟨_,rfl⟩
    have l := left _ mem
    rwa [e _ mem,unpack_pack] at l
  refine ⟨f,g,hf,hg,eq,left,fun t ht => ?_⟩
  obtain ⟨a,b,c,rfl⟩ := (three_spec _).mp ht
  rw [eq,e (pack a b c) ((q_spec _).mpr ⟨_,rfl⟩),unpack_pack]

/-- Descent uses replacement and uniqueness of the output, never a transversal. -/
theorem descend (Y : M.obj) (F : Real M → M.obj)
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → V A (fun a => F (x a)))
    (ht : ∀ x, M.mem (F x) Y) (hc : ∀ x y, E0 x y → F x = F y) :
    ∃ f, Maps M (Q M) Y f ∧ ∀ x, read M f (cls x) = F x := by
  let R := fun q v => ∃ x, q = cls x ∧ v = F x
  let G := fun q => pick M.empty (R q)
  have defn : V (base M) G := by
    apply V.pick (r:=R) (V.const _)
    unfold R
    apply D.exR
    exact ((V.root M).up.up.eq (vCls (RV.view (V.last _)))).and
      ((V.last _).up.eq (d (RV.view (V.last _))))
  have compute (x) : G (cls x) = F x := by
    apply pick_spec (p:=R (cls x)) ⟨x,rfl,rfl⟩
    rintro _ ⟨y,e,rfl⟩
    exact hc y x ((cls_eq _ _).mp e.symm)
  obtain ⟨f,hf,e⟩ := realize (Q M) Y G defn (by
    intro q hq
    obtain ⟨x,rfl⟩ := (q_spec _).mp hq
    rw [compute]
    exact ht x)
  exact ⟨f,hf,fun x => (e _ ((q_spec _).mpr ⟨_,rfl⟩)).trans (compute x)⟩

theorem cat_graph (a : Real M) : ∃ f, Maps M (Q M) (Deg M) f ∧
    ∀ z, read M f (cls z) = degree (join a z) :=
  descend (Deg M) _ (fun h => V.degree ((RV.const a).join h))
    (fun _ => (deg_spec _).mpr ⟨_,rfl⟩) (fun _ _ e => e.translate a)

end IU882
