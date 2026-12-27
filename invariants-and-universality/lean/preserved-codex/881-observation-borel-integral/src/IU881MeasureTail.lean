import IU881LowerIntegral
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : PriceData M)

theorem add_union_bound (l : M.mem L (NumberCuts M)) (z : M.mem Z (NumberCuts M))
    (b : ∀ i : N M, M.mem (read M F i.v) (NumberCuts M))
    (v : CutSup M (NumberCuts M) F Z)
    (h : ∀ i : N M, M.sub (CutAdd M (read M F i.v) L) Y) : M.sub (CutAdd M Z L) Y := by
  have e := cutSup_unique v (bounded_cuts_supremum (G:=F) b)
  have split {q : QPos M} (k : cutHas Z q) : ∃ i : N M, cutHas (read M F i.v) q := by
    rw [e] at k
    exact (unionValues_spec _ _).mp k
  intro t ht
  have g := qCode_read (((numerical_cut_spec _).mp (cutAdd_mem z l)).1 _ ht)
  have k : cutHas (CutAdd M Z L) (qRead M t) := by rwa [cutHas,g]
  rw [← g]
  rcases (cutAdd_has z l _).mp k with u|u|⟨p,q,a,c,w⟩
  · obtain ⟨i,t⟩ := split u
    exact h i _ ((cutAdd_has (b i) l _).mpr (.inl t))
  · exact h 0 _ ((cutAdd_has (b 0) l _).mpr (.inr (.inl u)))
  obtain ⟨i,s⟩ := split a
  exact h i _ ((cutAdd_has (b i) l _).mpr (.inr (.inr ⟨p,q,s,c,w⟩)))

theorem tail_small (m : NativeFair M μ) (e : M.mem E (ActualBorel M))
    (b : Maps M M.omega (ActualBorel M) F) (h : Increasing M F)
    (g : ∀ x, M.mem x E ↔ ∃ i : N M, M.mem x (read M F i.v)) (n : N M) :
    ∃ i : N M, M.sub (read M μ (ClopenDiff M E (read M F i.v))) (mesh n) := by
  have k := probability_continuity_below m.1 F E b e h g
  have u := m.1.1.2 _ e
  apply Classical.byContradiction
  intro bad
  apply cut_not_absorb_positive u (probability_cut_bounded m.1 e) (dyQ n 0)
  apply add_union_bound (mesh_mem n) u (fun i => (law_values m.1.1 b).2 _ i.ok) k
  intro i
  rw [values_read]
  have c := b.2 _ i.ok
  have f := m.1.1.2 _ c
  have l := m.1.1.2 _ (borel_diff_two e c)
  have r := (cut_comparable (mesh_mem n) l).resolve_right (fun z => bad ⟨i,z⟩)
  have y := finite_split (law_finite (fair_law m)) e c (fun x t => (g x).mpr ⟨i,t⟩)
  rw [y,cutAdd_comm l f]
  exact cut_add_mono f (mesh_mem n) f l (subId _) r

theorem roster_tail_small (m : NativeFair M μ) (b : Maps M M.omega (ActualBorel M) F) (n : N M) :
    ∃ i, M.sub (read M μ (ClopenDiff M (RosterUnion M F) (PrefixUnion M F i))) (mesh n) := by
  have c := (actualBorel_sigma M).2.2.2 _ b
  have f := word_table (vPrefixUnion (V.const F) (Num.norm (V.root M))) (prefixUnion_borel b)
  have h : Increasing M (wordGraph M (PrefixUnion M F)) := by
    intro i j l t
    rw [f.2,f.2,prefixUnion_spec,prefixUnion_spec]
    exact fun ⟨x,k,u,v⟩ => ⟨x,k,tll u l,v⟩
  have g (x) : M.mem x (RosterUnion M F) ↔
      ∃ i : N M, M.mem x (read M (wordGraph M (PrefixUnion M F)) i.v) := by
    rw [rosterUnion_spec]
    constructor
    · rintro ⟨v,i,r⟩
      exact ⟨S i,by rw [f.2,prefixUnion_spec]; exact ⟨v,i,next i,r⟩⟩
    rintro ⟨i,r⟩
    rw [f.2,prefixUnion_spec] at r
    obtain ⟨v,j,_,t⟩ := r
    exact ⟨v,j,t⟩
  obtain ⟨i,t⟩ := tail_small m c f.1 h g n
  exact ⟨i,by rwa [f.2] at t⟩

theorem prefix_sub (F : M.obj) (i : N M) : M.sub (PrefixUnion M F i) (RosterUnion M F) := by
  intro t h
  obtain ⟨x,j,_,w⟩ := (prefixUnion_spec _ _ _).mp h
  exact (rosterUnion_spec _ _).mpr ⟨x,j,w⟩

theorem prefix_acc {W : M.obj → M.obj} (h : FiniteAdd M W)
    (b : Maps M M.omega (ActualBorel M) F) (s : DisjointRoster M F) :
    Accumulates M (fun i => W (PrefixUnion M F i)) (fun i => W (read M F i.v)) := by
  refine ⟨h.code (vPrefixUnion (V.const F) (Num.norm (V.root M))),
    fun i => h.value (prefixUnion_borel b i),fun i => h.value (b.2 _ i.ok),?_,fun i => ?_⟩
  · rw [prefixUnion_zero,h.start]
  have r := b.2 _ i.ok
  have e : PrefixUnion M F (S i) = TapeUnion M (PrefixUnion M F i) (read M F i.v) :=
    M.ext _ _ fun t => (prefixUnion_succ _ _ ((actualBorel_spec _).mp r).1 t).trans (tapeUnion_spec _ _ _).symm
  rw [e]
  apply h.add (prefixUnion_borel b _) r
  rintro t ⟨x,y⟩
  obtain ⟨_,j,l,u⟩ := (prefixUnion_spec _ _ _).mp x
  exact s _ _ l t ⟨u,y⟩

theorem rawIntegral_law : FiniteCutLaw M (rawIntegralLaw d) := by
  have m := rawIntegral_maps d
  have f := integral_finite d
  refine ⟨m,?_,fun X x => ?_,fun F b s => ?_⟩
  · rw [rawIntegral_read d (borel_empty _),f.start]
  · rw [rawIntegral_read d x]
    exact subChain (integral_dom d x) (probability_cut_bounded d.m.1 x)
  have c := (actualBorel_sigma M).2.2.2 _ b
  have u := law_values m b
  have v := accSum (t:=fun i => lowerIntegral d (read M F i.v)) u (fun i => by
    rw [values_read,rawIntegral_read d (b.2 _ i.ok)])
  have y (i) := accEq v (prefix_acc f b s) (fun _ => rfl) i
  rw [rawIntegral_read d c]
  apply eqSub
  · apply mesh_close (f.value c) (countableCutSum_mem u)
    intro n
    obtain ⟨i,t⟩ := roster_tail_small d.m b n
    have l := prefixUnion_borel b i
    have k := borel_diff_two c l
    rw [finite_split f c l (prefix_sub _ _),cutAdd_comm (f.value k) (f.value l)]
    apply cut_add_mono (f.value l) (f.value k) (countableCutSum_mem u) (mesh_mem n) _
      (subChain (integral_dom d k) t)
    intro x h
    exact (countableCutSum_has _ _).mpr ⟨i,by rw [y]; exact h⟩
  intro t h
  obtain ⟨i,w⟩ := (countableCutSum_has _ _).mp h
  rw [y] at w
  exact finite_mono f c (prefixUnion_borel b _) (prefix_sub _ _) t w

def observationIntegral :=
  graphOn M (ActualBorel M) (fun E => lowerIntegral d (obsPull M d.G d.B E))

theorem obsIntegral_read (x : M.mem X (ActualBorel M)) :
    read M (observationIntegral d) X = lowerIntegral d (obsPull M d.G d.B X) :=
  rd_graph (integralV d (obsPullV _ _ (V.root M))) x

theorem obsIntegral_law : FiniteCutLaw M (observationIntegral d) := by
  apply pull_graph_law d.e (rawIntegral_law d)
  · exact maps_graph (integralV d (obsPullV _ _ (V.root M)))
      (fun _ b => integral_cut d (pull_borel d.e b))
  intro X h
  rw [obsIntegral_read d h,rawIntegral_read d (pull_borel d.e h)]
end IU881.Freeze
