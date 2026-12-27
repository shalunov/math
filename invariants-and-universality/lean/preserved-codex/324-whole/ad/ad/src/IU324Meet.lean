import IU322UnaryTransport
import CEFinite

open IU16410 IU823FO Classical IU322.Internal
noncomputable section
namespace IU324AD
universe u
variable {M : Model.{u}} {t e l g D S w : M.obj}
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

/-- The composite is a graph of the original model, on the exact small-set
domain.  The support table is the printed positive unary cell. -/
structure Thinning (M : Model.{u}) (t e l g : M.obj) : Prop where
  original : injection M t (space M) (space M)
  setup : IU311Internal.Copy M e l
  inj : injection M g (hat M) (space M)
  ev : ∀ x, M.mem x (hat M) → read M g x = read M t (read M e x)
  free : ∀ x, M.mem x (hat M) → ∀ w, M.mem w (read M g x) ↔
    ∃ d, IU311Internal.Small M d ∧ M.sub d x ∧ piece M t e d w
  unique : ∀ d f w, piece M t e d w → piece M t e f w → d = f
  rich : ∀ d, IU311Internal.Small M d → M.sub d (IU311Internal.Cantor M) →
    ∃ B, IU311Internal.X M B ∧ ∀ w, M.mem w B ↔ piece M t e d w

theorem thin (source : IU311Internal.Printed311AD M)
    (ht : injection M t (space M) (space M)) : ∃ e l g, Thinning M t e l g := by
  obtain ⟨e,l,h,_,_,_,sections⟩ := source _ _ _ _ _ _ (unary_family M ht)
    (IU311Internal.family_empty M M.Ordinal)
  obtain ⟨union,unique,rich,_⟩ := sections _ _ _ (full_cell M)
  obtain ⟨g,hg,ev⟩ := IU311Internal.map_exists (hat M)
    (f:=fun x => read M t (read M e x)) ((V.const t).rd ((V.const e).rd (V.root M)))
  have he := copy_injection M h
  have gi : injection M g (hat M) (space M) := by
    refine ⟨hg,fun x hx => ?_,fun x y hx hy eq => ?_⟩
    · rw [ev _ hx]
      exact ht.2.1 _ (he.2.1 x hx)
    · rw [ev _ hx,ev _ hy] at eq
      exact he.2.2 _ _ hx hy (ht.2.2 _ _ (he.2.1 x hx) (he.2.1 y hy) eq)
  refine ⟨e,l,g,ht,h,gi,ev,?_,unique,rich ?_⟩
  · intro x hx w
    rw [ev _ hx]
    have k := (mem_hat M _).mp hx
    exact (hit_iff M h t x w k).symm.trans (union x ((roster_small M _).mpr k) w)
  · have a := (mem_hat M _).mpr (small_zero M)
    have b := (mem_hat M _).mpr (small_one M)
    by_contra no
    apply zero_ne M
    apply gi.2.2 _ _ a b
    rw [ev _ a,ev _ b]
    apply M.ext
    intro w
    rw [← hit_iff M h _ _ w (small_zero M),← hit_iff M h _ _ w (small_one M)]
    have az := (roster_small M _).mpr (small_zero M)
    have bo := (roster_small M _).mpr (small_one M)
    constructor
    · exact fun u => byContradiction fun nu => no ⟨_,_,w,az,bo,u,nu⟩
    · exact fun u => byContradiction fun nu => no ⟨_,_,w,bo,az,u,nu⟩

theorem Thinning.graph_unique (H : Thinning M t e l g) {k : M.obj}
    (hk : IU311Internal.On M (hat M) k)
    (ek : ∀ x, M.mem x (hat M) → read M k x = read M t (read M e x)) : k = g :=
  IU311Internal.On.ext hk H.inj.1 fun x hx => (ek x hx).trans (H.ev x hx).symm

def meet (M : Model.{u}) (D : M.obj) :=
  CE321.cut M (M.sUnion D) (fun w => ∀ s, M.mem s D → M.mem w s)

theorem dmeet {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj} (d : V A f) :
    V A (fun z => meet M (f z)) := by unfold meet; ob

theorem meet_iff (pos : ∃ s, M.mem s D) (x : M.obj) :
    M.mem x (meet M D) ↔ ∀ s, M.mem s D → M.mem x s := by
  obtain ⟨s,hs⟩ := pos
  unfold meet
  rw [CE321.mem_cut _ (by fo)]
  exact ⟨And.right,fun k => ⟨(M.union_spec _ _).mpr ⟨s,hs,k s hs⟩,k⟩⟩

theorem hat_down {a b : M.obj} (h : M.mem a (hat M)) (sb : M.sub b a) :
    M.mem b (hat M) := by
  apply (mem_hat M _).mpr
  obtain ⟨c,f,_,r,i⟩ := (mem_hat M _).mp h
  obtain ⟨k,hk,eq⟩ := IU311Internal.map_exists b ((V.const f).rd (V.root M))
  refine ⟨fun x hx => c x (sb x hx),k,hk,fun x hx => ?_,fun x y hx hy he => ?_⟩
  · rw [eq x hx]
    exact r x (sb x hx)
  · rw [eq x hx,eq y hy] at he
    exact i _ _ (sb _ hx) (sb _ hy) he

theorem small_meet (pos : ∃ s, M.mem s D) (sub : M.sub D (hat M)) :
    M.mem (meet M D) (hat M) := by
  obtain ⟨s,hs⟩ := pos
  exact hat_down (sub _ hs)
    (fun x hx => (meet_iff ⟨s,hs⟩ x).mp hx s hs)

def push (M : Model.{u}) (g D : M.obj) := CE321.img M D (read M g)

theorem push_iff (g D x : M.obj) :
    M.mem x (push M g D) ↔ ∃ s, M.mem s D ∧ x = read M g s :=
  CE321.mem_img _ ((V.const g).rd (V.root M)) _

theorem pushed (g : M.obj) (h : M.mem S D) : M.mem (read M g S) (push M g D) :=
  (push_iff g D _).mpr ⟨_,h,rfl⟩

/-- No external cardinality restriction on the internal family D. -/
theorem Thinning.commutes (H : Thinning M t e l g)
    (pos : ∃ s, M.mem s D) (sub : M.sub D (hat M)) :
    read M g (meet M D) = meet M (push M g D) := by
  have hm := small_meet pos sub
  obtain ⟨s,hs⟩ := pos
  apply M.ext
  intro w
  rw [H.free _ hm,meet_iff ⟨_,pushed g hs⟩]
  constructor
  · rintro ⟨F,hF,sb,p⟩ y hy
    obtain ⟨x,hx,rfl⟩ := (push_iff _ _ _).mp hy
    exact (H.free x (sub x hx) w).mpr ⟨F,hF,fun r hr =>
      (meet_iff ⟨s,hs⟩ _).mp (sb r hr) x hx,p⟩
  · intro all
    obtain ⟨F,hF,_,p⟩ := (H.free s (sub s hs) w).mp (all _ (pushed g hs))
    refine ⟨F,hF,fun r hr => (meet_iff ⟨s,hs⟩ r).mpr fun x hx => ?_,p⟩
    obtain ⟨G,_,sb,q⟩ := (H.free x (sub x hx) w).mp (all _ (pushed g hx))
    exact sb _ (H.unique F G w p q ▸ hr)

/-- An entire internally countably infinite block with the required
incidence profile, simultaneously for every small argument. -/
theorem Thinning.venn (H : Thinning M t e l g) {z : M.obj}
    (hz : M.mem z (IU311Internal.Cantor M)) :
    ∃ B, M.mem B (space M) ∧ ∀ w, M.mem w B → ∀ x, M.mem x (hat M) →
      (M.mem w (read M g x) ↔ M.mem z x) := by
  obtain ⟨n,hn,k,hk,rng,ki,_⟩ := singleton_finite M z
  have hd : IU311Internal.Small M (M.singleton z) := ⟨⟨n,hn⟩,k,hk,ki,rng⟩
  have sing (y) : M.mem y (M.singleton z) ↔ y = z := by
    rw [Sets.singleton,M.pair_spec,or_self]
  obtain ⟨B,hB,eq⟩ := H.rich _ hd (fun y hy => ((sing y).mp hy).symm ▸ hz)
  refine ⟨B,(mem_space M _).mpr ((roster_large M _).mp hB),fun w hw x hx => ?_⟩
  rw [H.free x hx]
  have p := (eq w).mp hw
  constructor
  · rintro ⟨F,_,sb,q⟩
    rw [H.unique F _ w q p] at sb
    exact sb _ ((sing z).mpr rfl)
  · intro a
    exact ⟨_,hd,fun y hy => ((sing y).mp hy).symm ▸ a,p⟩

end IU324AD
