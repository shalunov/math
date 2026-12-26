import IU322ShapeBridge

/-! Direct specialization of the published internal unary-list contract
to the graph of an arbitrary further injection. -/
open IU16410 IU823FO Set Function
open scoped Classical
noncomputable section
namespace IU322.Internal
universe u
variable (M : Model.{u})
set_option maxHeartbeats 1400000

abbrev oneIndex := (1 : N M).v

theorem mem_one (a : M.obj) : M.mem a (oneIndex M) ↔ a = M.empty := by
  change M.mem a (M.succ M.empty) ↔ _
  rw [succ_mem,or_iff_right (M.empty_spec a)]

theorem index_ordinal : M.Ordinal (oneIndex M) := by
  have tr : M.isTrans (oneIndex M) := by
    intro a ha
    obtain rfl := (mem_one M _).mp ha
    exact fun x hx => (M.empty_spec x hx).elim
  refine ⟨tr,?_,?_⟩
  · intro a ha
    obtain rfl := (mem_one M _).mp ha
    exact fun x hx => (M.empty_spec x hx).elim
  · exact fun i j hi hj => .inl (((mem_one M _).mp hi).trans ((mem_one M _).mp hj).symm)

theorem unary_spec (s : M.obj) :
    IU311Internal.On M (oneIndex M) (IU311Internal.unary M s) ∧
    ∀ i, M.mem i (oneIndex M) → read M (IU311Internal.unary M s) i = s :=
  IU311Internal.tab_spec _ (V.const _)

theorem unary_input_of {s : M.obj} (h : IU311Internal.X M s) :
    IU311Internal.Input M (oneIndex M) (IU311Internal.unary M s) := by
  refine ⟨(unary_spec M _).1,fun i j hi hj _ =>
    ((mem_one M _).mp hi).trans ((mem_one M _).mp hj).symm,fun i hi => ?_⟩
  rwa [(unary_spec M _).2 _ hi]

def unaryMap (t : M.obj) := IU311Internal.tab M (IU311Internal.Inputs M (oneIndex M))
    (fun q => read M t (read M q M.empty))

theorem unaryMap_spec (t : M.obj) :
    IU311Internal.On M (IU311Internal.Inputs M (oneIndex M)) (unaryMap M t) ∧
    ∀ q, M.mem q (IU311Internal.Inputs M (oneIndex M)) →
      read M (unaryMap M t) q = read M t (read M q M.empty) :=
  IU311Internal.tab_spec _ ((V.const _).rd ((V.root M).rd (V.const _)))

def arOne := IU311Internal.unary M (oneIndex M)
def roster (t : M.obj) := IU311Internal.unary M (unaryMap M t)
def slot := IU311Internal.unary M M.empty

theorem unary_family {t : M.obj} (ht : injection M t (space M) (space M)) :
    IU311Internal.Family M (oneIndex M) (arOne M) (roster M t) (IU311Internal.Xh M) := by
  refine ⟨index_ordinal M,(unary_spec M _).1,(unary_spec M _).1,fun j hj => ?_⟩
  unfold arOne roster
  rw [(unary_spec M _).2 _ hj,(unary_spec M _).2 _ hj]
  refine ⟨(1 : N M).ok,(unaryMap_spec M _).1,fun q hq => ?_⟩
  rw [(unaryMap_spec M _).2 _ ((IU311Internal.mem_inputs _ _).mpr hq)]
  have k := (roster_large M _).mp (hq.2.2 _ ((mem_one M _).mpr rfl))
  exact ((roster_large M _).mpr
    ((mem_space M _).mp (ht.2.1 _ ((mem_space M _).mpr k)))).1

theorem full_cell :
    IU311Internal.Cell M (oneIndex M) (arOne M) (oneIndex M) (slot M) (oneIndex M) := by
  have h := (mem_one M _).mpr rfl
  refine ⟨⟨(1 : N M).ok,(unary_spec M _).1,fun i hi => ?_⟩,fun _ => id,
    fun eq => M.empty_spec M.empty (eq ▸ h)⟩
  unfold slot arOne
  rw [(unary_spec M _).2 _ hi]
  exact ⟨h,(unary_spec M _).2 _ h⟩

def hit (t e x w : M.obj) :=
  IU311Internal.Emits M (roster M t) e (oneIndex M) (slot M) (oneIndex M) x w

theorem hit_iff {e l : M.obj} (h : IU311Internal.Copy M e l)
    (t x w : M.obj) (hx : Small M x) :
    hit M t e x w ↔ M.mem w (read M t (read M e x)) := by
  have h0 := (mem_one M _).mpr rfl
  have k := unary_input_of M (h.2.2.1 x ((roster_small M _).mpr hx))
  have ev (i) (hi : M.mem i (oneIndex M)) :
      read M (read M (roster M t) (read M (slot M) i))
        (IU311Internal.unary M (read M e x)) = read M t (read M e x) := by
    unfold slot roster
    rw [(unary_spec M _).2 _ hi,(unary_spec M _).2 _ h0,
      (unaryMap_spec M _).2 _ ((IU311Internal.mem_inputs _ _).mpr k),(unary_spec M _).2 _ h0]
  constructor
  · intro a
    have k' := (a _ h0).mp h0
    rwa [ev _ h0] at k'
  · exact fun a i hi => iff_of_true hi (by rw [ev _ hi]; exact a)

def piece (t e d w : M.obj) := IU311Internal.Block M (oneIndex M) (arOne M)
  (roster M t) e (oneIndex M) (slot M) (oneIndex M) d w

/-- Specialization of a positive one-entry mask. Its whole support is
the actual intersection of every input on which the value occurs. -/
theorem unary_comparison {t e l : M.obj} (ht : injection M t (space M) (space M))
    (h : IU311Internal.Copy M e l)
    (sections : IU311Internal.Sections M (oneIndex M) (arOne M) (roster M t) e)
    (r s : Rule) :
    ((∀ p q, M.mem p (pairs M (space M)) → M.mem q (pairs M (space M)) →
      (actual M r (onPair M t p) = actual M r (onPair M t q) ↔
       actual M s (onPair M t p) = actual M s (onPair M t q))) → r = s) ∧
    ((∀ p q, M.mem p (pairs M (space M)) → M.mem q (pairs M (space M)) →
      (actual M r (onPair M t p) = actual M r (onPair M t q) ↔
       actual M s p = actual M s q)) → r = s) := by
  obtain ⟨union,unique,rich,_⟩ := sections _ _ _ (full_cell M)
  let v := read M t ∘ read M e
  have free (x w) (hx : Small M x) :
      M.mem w (v x) ↔ ∃ d, IU311Internal.Small M d ∧ M.sub d x ∧ piece M t e d w :=
    (hit_iff M h t x w hx).symm.trans (union x ((roster_small M _).mpr hx) w)
  have support (d w) (hd : IU311Internal.Small M d) (sub : M.sub d (IU311Internal.Cantor M))
      (p : piece M t e d w) (z) : supp M v w z ↔ M.mem z d := by
    have k : Small M d := by
      obtain ⟨n,f,hf,fi,rng⟩ := hd
      have tr : ∀ n : N M, M.sub n.v M.omega := by
        intro j
        apply IU823FO.D.ind (r:=fun i => M.sub i.v M.omega) _ _ _ j
        · unfold Sets.sub
          fo
        · exact fun i hi => (M.empty_spec i hi).elim
        · intro i ih a ha
          exact ((succ_mem M i.v a).mp ha).elim (ih a) (fun eq => eq.symm ▸ i.ok)
      exact ⟨sub,f,hf,fun i hi => tr n _ (rng i hi),fi⟩
    constructor
    · exact fun a => a d k ((free d w k).mpr ⟨d,hd,fun _ => id,p⟩)
    · intro a x hx hw
      obtain ⟨d',_,sb,hb⟩ := (free x w hx).mp hw
      exact sb _ (unique d d' w p hb ▸ a)
  apply no_collapse M t e ht (copy_injection M h) (copy_shapes M h) _ _ r s
  · intro w a b ha hb hw loc
    obtain ⟨d,hd,sub,p⟩ := (free a w ha).mp hw
    refine (free b w hb).mpr ⟨d,hd,fun z hz => ?_,p⟩
    exact (loc z ((support d w hd (fun x k => ha.1 x (sub _ k)) p z).mpr hz)).mp (sub z hz)
  · rintro ⟨a,b,ha,hb,ne⟩ z hz
    have varies : IU311Internal.Varies M (roster M t) e (oneIndex M) (slot M) (oneIndex M) := by
      by_contra no
      apply ne
      apply M.ext
      intro w
      rw [← hit_iff M h _ _ w ha,← hit_iff M h _ _ w hb]
      constructor
      · exact fun u => Classical.byContradiction fun nu => no ⟨a,b,w,(roster_small M _).mpr ha,
          (roster_small M _).mpr hb,u,nu⟩
      · exact fun u => Classical.byContradiction fun nu => no ⟨b,a,w,(roster_small M _).mpr hb,
          (roster_small M _).mpr ha,u,nu⟩
    obtain ⟨n,hn,g,hg,rng,gi,_⟩ := singleton_finite M z
    have hd : IU311Internal.Small M (M.singleton z) := ⟨⟨n,hn⟩,g,hg,gi,rng⟩
    have sub : M.sub (M.singleton z) (IU311Internal.Cantor M) := by
      intro x hx
      rw [Sets.singleton,M.pair_spec,or_self] at hx
      rw [hx]
      exact (M.power_spec _ _).mpr hz
    obtain ⟨B,⟨_,f,_,_,inB⟩,eq⟩ := rich varies _ hd sub
    have p := (eq _).mp (inB _ M.infinity.1.1)
    obtain ⟨x,hx,occ⟩ := p.2
    have k := (roster_small M _).mp hx
    exact ⟨_,⟨x,k,(hit_iff M h _ _ _ k).mp occ⟩,support _ _ hd sub p⟩

/-- The same parametrization works for all comparisons. No mixed
equality hypothesis is needed for this noncollapse argument. -/
theorem no_merge_of_printed (source : IU311Internal.Printed311AD M)
    (t : M.obj) (ht : injection M t (space M) (space M)) :
    ∀ r s : Rule,
    ((∀ p q, M.mem p (pairs M (space M)) → M.mem q (pairs M (space M)) →
      (actual M r (onPair M t p) = actual M r (onPair M t q) ↔
       actual M s (onPair M t p) = actual M s (onPair M t q))) → r = s) ∧
    ((∀ p q, M.mem p (pairs M (space M)) → M.mem q (pairs M (space M)) →
      (actual M r (onPair M t p) = actual M r (onPair M t q) ↔
       actual M s p = actual M s q)) → r = s) := by
  obtain ⟨e,l,h,_,_,_,sections⟩ := source _ _ _ _ _ _ (unary_family M ht)
    (IU311Internal.family_empty M M.Ordinal)
  exact unary_comparison M ht h sections

end IU322.Internal
