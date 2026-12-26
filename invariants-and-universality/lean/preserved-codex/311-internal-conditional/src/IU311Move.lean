import IU311Windows
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

structure Swap (M : Model.{u}) (d u layout f : M.obj) : Prop where
  graph : On M d f
  into : ∀ i, M.mem i d → M.mem (read M f i) d
  inv : ∀ i, M.mem i d → read M f (read M f i) = i
  same : ∀ i, M.mem i d → read M layout (read M f i) = read M layout i
  fixed : ∀ i y, M.atPair u i y → read M f i = i

def move (M : Model.{u}) (d f x : M.obj) :=
  tab M d fun i => read M x (read M f i)

theorem vMove {Γ : Type u} {A : Ctx M Γ} {a b c : Γ → M.obj}
    (ha : V A a) (hb : V A b) (hc : V A c) :
    V A (fun t => move M (a t) (b t) (c t)) :=
  vTab ha (hc.up.rd (hb.up.rd (V.last _)))

variable {d u layout f x a : M.obj}

theorem move_spec (d f x : M.obj) :
    On M d (move M d f x) ∧ ∀ i, M.mem i d →
      read M (move M d f x) i = read M x (read M f i) := tab_spec _ (by obj311)

theorem Swap.fits (h : Swap M d u layout f) (hx : Fits M d u x) :
    Fits M d u (move M d f x) := by
  obtain ⟨g,e⟩ := move_spec d f x
  refine ⟨⟨g,fun i hi => ?_⟩,fun z hz => ?_⟩
  · rw [e _ hi]
    exact hx.1.2 _ (h.into _ hi)
  obtain ⟨i,hi,rfl⟩ := (hx.1.1 z).mp (hx.2 z hz)
  exact (g _).mpr ⟨_,hi,by rw [e _ hi,h.fixed i _ hz]⟩

theorem Swap.twice (h : Swap M d u layout f) (hx : Fits M d u x) :
    move M d f (move M d f x) = x := by
  apply On.ext (move_spec _ _ _).1 hx.1.1
  intro i hi
  rw [(move_spec _ _ _).2 _ hi,(move_spec _ _ _).2 _ (h.into _ hi),h.inv _ hi]

theorem Swap.invariant (h : Swap M d u layout f) (hx : Fits M d u x) (n H : M.obj) :
    observed M n H d layout (move M d f x) = observed M n H d layout x := by
  have e : presented M n d layout (move M d f x) = presented M n d layout x := by
    apply On.ext (tab_spec _ (f:=gather M d layout (move M d f x))
      (vGather (V.const _) (V.const _) (V.const _) (V.root M))).1
      (tab_spec _ (f:=gather M d layout x)
      (vGather (V.const _) (V.const _) (V.const _) (V.root M))).1
    intro i hi
    apply M.ext
    intro z
    change M.mem z (read M (presented M n d layout (move M d f x)) i) ↔ M.mem z (read M (presented M n d layout x) i)
    rw [presentation_spec (h.fits hx).1 hi,presentation_spec hx.1 hi]
    constructor
    · rintro ⟨j,hj,he,rfl⟩
      exact ⟨_,h.into _ hj,by rwa [h.same _ hj],((move_spec _ _ _).2 _ hj).symm⟩
    · rintro ⟨j,hj,he,rfl⟩
      exact ⟨_,h.into _ hj,by rwa [h.same _ hj],by
        rw [(move_spec _ _ _).2 _ (h.into _ hj),h.inv _ hj]⟩
  unfold observed
  rw [e]

theorem Swap.closed (h : Swap M d u layout f) (ha : Small M a) (ad : M.sub a d) :
    ∃ b, Small M b ∧ M.sub b d ∧ M.sub a b ∧
      ∀ i, M.mem i a → M.mem (read M f i) b := by
  obtain ⟨c,hc⟩ := IU823FO.replace a (f:=read M f) (by obj311)
  have sm := ha.image (f:=read M f) (by obj311) (b:=c) (fun y => (hc y).trans
    (exists_congr fun _ => and_congr_right fun _ => eq_comm))
  refine ⟨_,ha.union sm,fun i hi => ?_,fun _ hi => (plus_mem _ _ _ _).mpr (.inl hi),
    fun _ hi => (plus_mem _ _ _ _).mpr (.inr ((hc _).mpr ⟨_,hi,rfl⟩))⟩
  rcases (plus_mem _ _ _ _).mp hi with e|e
  · exact ad _ e
  obtain ⟨j,hj,rfl⟩ := (hc _).mp e
  exact h.into _ (ad _ hj)

theorem Swap.cyl {b y : M.obj} {n : N M} (d f : M.obj) (ad : M.sub a d)
    (h : ∀ i, M.mem i a → M.mem (read M f i) b) (c : cylinder M b n x y) :
    cylinder M a n (move M d f x) (move M d f y) := by
  intro i hi k hk
  rw [(move_spec _ _ _).2 _ (ad _ hi),(move_spec _ _ _).2 _ (ad _ hi)]
  exact c _ (h i hi) k hk

def pullPatch (M : Model.{u}) (d f U : M.obj) :=
  cut M (Boards M d) fun x => M.mem (move M d f x) U
theorem pull_iff (hx : Fits M d u x) (f U : M.obj) :
    M.mem x (pullPatch M d f U) ↔ M.mem (move M d f x) U := by
  rw [pullPatch,mem_cut _ (by repeat' first | with_reducible apply vMove | sBoard),
    and_iff_right ((mem_boards _ _).mpr hx.1)]

theorem Swap.opened (h : Swap M d u layout f) {U : M.obj} (ho : OpenRel M d u U) :
    OpenRel M d u (pullPatch M d f U) := by
  intro x hx hu
  obtain ⟨a,ha,ad,n,hc⟩ := ho _ (h.fits hx) ((pull_iff hx _ _).mp hu)
  obtain ⟨b,hb,bd,_,he⟩ := h.closed ha ad
  exact ⟨b,hb,bd,n,fun y hy c => (pull_iff hy _ _).mpr (hc _ (h.fits hy) (cyl d f ad he c))⟩

theorem Swap.dense (h : Swap M d u layout f) {U : M.obj} (ho : DenseRel M d u U) :
    DenseRel M d u (pullPatch M d f U) := by
  intro x hx a ha ad n
  obtain ⟨b,hb,bd,_,he⟩ := h.closed ha ad
  obtain ⟨y,hy,c,hu⟩ := ho _ (h.fits hx) b hb bd n
  have e := cyl d f ad he c
  rw [h.twice hx] at e
  exact ⟨_,h.fits hy,e,(pull_iff (h.fits hy) _ _).mpr (by rwa [h.twice hy])⟩

theorem Swap.residual (h : Swap M d u layout f) {R : M.obj → Prop} (hr : Residual M d u R) :
    Residual M d u (fun y => R (move M d f y)) := by
  obtain ⟨G,hG,pass⟩ := hr
  obtain ⟨g,hg,he⟩ := map_exists M.omega (f:=fun i => pullPatch M d f (read M G i))
    (by unfold pullPatch; repeat' first | with_reducible apply vMove | sBoard)
  refine ⟨g,⟨hg,fun i => ?_⟩,fun x hx hp => pass _ (h.fits hx) ?_⟩
  · rw [he _ i.ok]
    exact ⟨h.opened (hG.2 i).1,h.dense (hG.2 i).2⟩
  intro i
  exact (pull_iff hx _ _).mp (by rw [← he _ i.ok]; exact hp i)


def Movable (M : Model.{u}) (d u layout : M.obj) :=
  ∀ a, Small M a → M.sub a d → ∃ f, Swap M d u layout f ∧
    ∀ i, M.mem i a → M.mem (read M f i) a → ∃ y, M.atPair u i y

theorem patch_move {U V : M.obj} (h : Movable M d u layout)
    (hu : Patch M d u U) (hv : Patch M d u V) :
    ∃ f, Swap M d u layout f ∧ ∃ T, Patch M d u T ∧ ∀ z, Fits M d u z →
      M.mem z T → M.mem z U ∧ M.mem (move M d f z) V := by
  obtain ⟨ou,x,hx,xu⟩ := hu
  obtain ⟨ov,y,hy,yv⟩ := hv
  obtain ⟨a,ha,ad,n,na⟩ := ou x hx xu
  obtain ⟨b,hb,bd,m,mb⟩ := ov y hy yv
  obtain ⟨f,hf,esc⟩ := h _ (ha.union hb) (fun i hi =>
    ((plus_mem _ _ _ _).mp hi).elim (ad i) (bd i))
  let T := cut M U (fun z => M.mem z (pullPatch M d f V))
  have spec (z) : M.mem z T ↔ M.mem z U ∧ M.mem z (pullPatch M d f V) :=
    mem_cut _ (by obj311) _
  refine ⟨f,hf,T,⟨?_,?_⟩,fun z hz ht => ⟨((spec _).mp ht).1,
    (pull_iff hz _ _).mp ((spec _).mp ht).2⟩⟩
  · intro z hz ht
    obtain ⟨r,hr,rd,l,hl⟩ := ou _ hz ((spec _).mp ht).1
    obtain ⟨s,hs,sd,k,hk⟩ := hf.opened ov _ hz ((spec _).mp ht).2
    obtain ⟨p,hp,hp'⟩ : ∃ p, l ≤ p ∧ k ≤ p := by
      rcases split_lt l k with h|h
      · exact ⟨_,le_of_lt h,refl _⟩
      · exact ⟨_,refl _,h⟩
    exact ⟨_,hr.union hs,fun i hi => ((plus_mem _ _ _ _).mp hi).elim (rd i) (sd i),
      p,fun w hw cw => (spec w).mpr
      ⟨hl _ hw (fun i hi j hj => cw i ((plus_mem _ _ _ _).mpr (.inl hi)) _ (tll hj hp)),
       hk _ hw (fun i hi j hj => cw i ((plus_mem _ _ _ _).mpr (.inr hi)) _ (tll hj hp'))⟩⟩
  obtain ⟨z,hz,ez⟩ := map_exists d
    (f:=fun i => if M.mem (read M f i) b then read M y (read M f i) else read M x i)
    (by apply IU823FO.V.ite <;> obj311)
  have agrees (i) (hi : M.mem i d) (r) (hh : M.atPair u i r) : read M z i = r := by
    rw [ez i hi,hf.fixed i _ hh]
    split
    · exact read_on hy.1.1 (hy.2 _ hh)
    · exact read_on hx.1.1 (hx.2 _ hh)
  have fit : Fits M d u z := by
    refine ⟨⟨hz,fun i hi => ?_⟩,fun t ht => ?_⟩
    · rw [ez i hi]
      split
      · exact hy.1.2 _ (hf.into i hi)
      · exact hx.1.2 _ hi
    obtain ⟨i,hi,rfl⟩ := (hx.1.1 _).mp (hx.2 _ ht)
    exact (hz _).mpr ⟨_,hi,by rw [agrees i hi _ ht]⟩
  refine ⟨z,fit,(spec _).mpr ⟨na z fit ?_,(pull_iff fit _ _).mpr (mb _ (hf.fits fit) ?_)⟩⟩
  · intro i hi j _
    by_cases e : M.mem (read M f i) b
    · obtain ⟨r,hr⟩ := esc i ((plus_mem _ _ _ _).mpr (.inl hi)) ((plus_mem _ _ _ _).mpr (.inr e))
      rw [agrees i (ad _ hi) r hr,read_on hx.1.1 (hx.2 _ hr)]
    · rw [ez i (ad _ hi),ite_eq_right e]
  · intro i hi j _
    rw [(move_spec _ _ _).2 _ (bd _ hi),ez _ (hf.into _ (bd _ hi)),
      hf.inv _ (bd _ hi),ite_eq_left hi]

def FibreBP (M : Model.{u}) (d u : M.obj) (R : M.obj → Prop) :=
  ∃ U, OpenRel M d u U ∧ Residual M d u (fun x => R x ↔ M.mem x U)

theorem zero_one {R : M.obj → Prop} (hc : CategoryRules M d u) (h : Movable M d u layout)
    (bp : FibreBP M d u R) (bn : FibreBP M d u (fun x => ¬ R x))
    (inv : ∀ f, Swap M d u layout f → ∀ x, Fits M d u x → R x → R (move M d f x)) :
    Residual M d u R ∨ Residual M d u (fun x => ¬ R x) := by
  obtain ⟨U,ho,hu⟩ := bp
  obtain ⟨V,ho',hv⟩ := bn
  by_cases eu : ∃ x, Fits M d u x ∧ M.mem x U
  · by_cases ev : ∃ x, Fits M d u x ∧ M.mem x V
    · obtain ⟨f,hf,T,ht,he⟩ := patch_move h ⟨ho,eu⟩ ⟨ho',ev⟩
      obtain ⟨x,hx,u,h1,h2⟩ := meet_two hc ht hu (hf.residual hv)
      obtain ⟨xu,xv⟩ := he _ hx u
      exact (h2.mpr xv (inv _ hf _ hx (h1.mpr xu))).elim
    exact .inl (hv.mono fun x hx e => Classical.byContradiction fun hr => ev ⟨_,hx,e.mp hr⟩)
  exact .inr (hu.mono fun x hx e hr => eu ⟨_,hx,e.mp hr⟩)

theorem decided_observed {L n H : M.obj} (hc : CategoryRules M d u) (h : Movable M d u layout)
    (hl : ∀ x, ArrayOn M d x → read M L x = observed M n H d layout x)
    (bp : ∀ w, M.mem w (Cantor M) →
      FibreBP M d u (fun x => M.mem w (read M L x)) ∧
      FibreBP M d u (fun x => ¬ M.mem w (read M L x))) :
    Decided M d u L := by
  intro w hw
  apply zero_one hc h (bp _ hw).1 (bp _ hw).2
  intro f hf x hx
  rw [hl _ hx.1,hl _ (hf.fits hx).1,hf.invariant hx]
  exact id

end IU311Internal
