import Mass874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z D E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

variable {bL y' r' o' q' : M.obj}

theorem orbit_tuple (hq : Quotient M C I G Q) (ho : M.mem o Q) (hx : M.mem x o) :
    tuple M C I x := by
  obtain ⟨_,_,e⟩ := (hq o).mp ho
  exact ((e x).mp hx).1

theorem has_rep (ag : action M C I a G) (hq : Quotient M C I G Q) (ho : M.mem o Q) :
    ∃ x, M.mem x o := by
  obtain ⟨x,hx,k⟩ := (hq o).mp ho
  exact ⟨x,ZF.orbit_self ag hx k⟩

include z
theorem centered (hi : KF M I) (ag : action M C I a G)
    (hq : Quotient M C I G Q) (ho : M.mem o Q) (hx : M.mem x o) :
    orbit M C I G x o := by
  obtain ⟨_,_,e⟩ := (hq o).mp ho
  exact z.orbit_change hi ag e hx

theorem same_class (hi : KF M I) (ag : action M C I a G)
    (hq : Quotient M C I G Q) (ho : M.mem o Q) (ho' : M.mem o' Q)
    (hx : M.mem x o) (hy : M.mem y o') (hg : M.mem g G)
    (e : ∀ i, M.mem i I → M.app y i = M.app x (M.app g i)) : o = o' := by
  have k := centered z hi ag hq ho hx
  have u := z.orbit_change hi ag k ((k y).mpr ⟨orbit_tuple hq ho' hy,g,hg,e⟩)
  have v := centered z hi ag hq ho' hy
  exact z.ext _ _ fun t => (u t).trans (v t).symm

/- The normalization argument uses the marked pattern on both representatives
with the very same input. Surjectivity forces every marked position to be fixed. -/
omit z in
theorem normalized_fix (hk : M.sub K J) (hu : M.sub U I) (sur : M.Onto δ U K)
    (ha : action M C J b H) (hh : M.mem h H)
    (e : ∀ j, M.mem j J → M.app y' j = M.app y (M.app h j))
    (p₁ : Pattern M I J U δ x y) (p₂ : Pattern M I J U δ x y') :
    ∀ j, M.mem j K → M.app h j = j := by
  intro j hj
  obtain ⟨i,m,a'⟩ := sur _ hj
  have u := (p₂ i (hu i m) _ (hk _ hj)).mpr ⟨m,a'⟩
  unfold Mark at u
  rw [e j (hk j hj)] at u
  have v := (p₁ i (hu i m) _ ((ha.2.2 _ hh).1.2 _ (hk _ hj)).1).mp u
  exact v.2.symm.trans a'

theorem restrict_fix (ha : action M C J b H) (hk : M.sub K J)
    (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K) (ind : Induced M H K L F)
    (hh : M.mem h H) (fix : ∀ j, M.mem j K → M.app h j = j) :
    ∃ p, M.mem p F ∧ ∀ j, M.mem j L → M.app p j = M.app h j := by
  have hj : M.sub L J := fun _ t => ((hl _).mp t).1
  obtain ⟨hm,inj,_⟩ := ha.2.2 _ hh
  have cl (j) (m : M.mem j L) : M.mem (M.app h j) L := by
    refine (hl _).mpr ⟨(hm.2 _ (hj _ m)).1,fun t => ?_⟩
    have u := inj _ _ (hk _ t) (hj _ m) (fix _ t)
    exact ((hl _).mp m).2 (u ▸ t)
  obtain ⟨p,pm,e⟩ := z.restrict hm hj cl
  exact ⟨p,(ind p).mpr ⟨pm,h,hh,fix,e⟩,e⟩

theorem normalized_residual (hj : KF M J) (hu : M.sub U I) (hk : M.sub K J)
    (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K) (sur : M.Onto δ U K)
    (ha : action M C J b H) (ind : Induced M H K L F)
    (hy : Quotient M C J H Y) (ho : M.mem o Y)
    (hq : Quotient M C L F Q) (u : M.mem q Q) (v : M.mem q' Q)
    (w₁ : M.mem y o) (w₂ : M.mem y' o)
    (p₁ : Pattern M I J U δ x y) (p₂ : Pattern M I J U δ x y')
    (m : M.mem r q) (m' : M.mem r' q')
    (s : ∀ j, M.mem j L → M.app r j = M.app y j)
    (s' : ∀ j, M.mem j L → M.app r' j = M.app y' j) : q = q' := by
  have lj : M.sub L J := fun _ t => ((hl _).mp t).1
  obtain ⟨_,_,_,af⟩ := z.induced_action ha hk hl ind
  obtain ⟨_,h,hh,e⟩ := (centered z hj ha hy ho w₁ _).mp w₂
  obtain ⟨p,hp,ep⟩ := restrict_fix z ha hk hl ind hh
    (normalized_fix hk hu sur ha hh e p₁ p₂)
  refine same_class z (z.restricted_KF hj lj) af hq u v m m' hp ?_
  intro j t
  rw [s' j t,e _ (lj j t),s _ ((af.2.2 _ hp).1.2 _ t).1,ep _ t]

/- Read both pieces of a single output array at once. The former permutation
fixes the unmarked list, the latter lifts the residual action and fixes K. -/
omit z in
theorem simultaneous (ha : action M C J b H) (hk : M.sub K J)
    (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K) (ind : Induced M H K L F)
    (hh : M.mem h H) (fix : ∀ j, M.mem j L → M.app h j = j) (hp : M.mem p F) :
    ∃ u, M.mem u H ∧ (∀ j, M.mem j K → M.app u j = M.app h j) ∧
      ∀ j, M.mem j L → M.app u j = M.app p j := by
  obtain ⟨pm,k,hk',e,v⟩ := (ind _).mp hp
  obtain ⟨u,hu,w⟩ := (ha.2.2 _ hh).2.2.2.2 _ hk'
  refine ⟨u,hu,fun j m => ?_,fun j m => ?_⟩
  · rw [w _ (hk _ m),e _ m]
  · rw [w _ ((hl _).mp m).1,← v _ m,fix _ (pm.2 _ m).1]
end IU874.PermJoin
