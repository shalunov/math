import IU8101PSeries
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I μ E F : M.obj}

theorem pi_bound (p : Codes M X Dm C R) (a : M.sub I M.omega) (m : ChartLaw (piChart M X Dm I) μ)
    (e : Event (piChart M X Dm I) E) : M.sub (read M μ E) (CutOne M) := by
  obtain ⟨U,u,rfl⟩ := pi_generated p a e
  rw [←packed_read p _ _ u]
  exact probability_cut_bounded (packed_law p m) u

theorem pi_diff (p : Codes M X Dm C R) (a : M.sub I M.omega) (m : ChartLaw (piChart M X Dm I) μ)
    (e : Event (piChart M X Dm I) E) (f : Event (piChart M X Dm I) F) (h : M.sub F E) :
    read M μ E = CutAdd M (read M μ (ClopenDiff M E F)) (read M μ F) := by
  obtain ⟨U,u,rfl⟩ := pi_generated p a e
  obtain ⟨V,v,rfl⟩ := pi_generated p a f
  have t : Internal M (pack M Dm C I) := (pi_stream p I).defn
  have b : back M (Part M X I) (pack M Dm C I) (TapeMeet M U V) =
      back M (Part M X I) (pack M Dm C I) V := by
    apply M.ext
    intro z
    rw [back_spec t,tapeMeet_spec]
    refine ⟨fun l => (back_spec t _ _ _).mpr ⟨l.1,l.2.2⟩,fun l => ?_⟩
    exact ⟨((back_spec t _ _ _).mp l).1,((back_spec t _ _ _).mp (h z l)).2,((back_spec t _ _ _).mp l).2⟩
  have d : back M (Part M X I) (pack M Dm C I) (ClopenDiff M U (TapeMeet M U V)) =
      ClopenDiff M (back M (Part M X I) (pack M Dm C I) U) (back M (Part M X I) (pack M Dm C I) V) := by
    apply M.ext
    intro z
    simp only [back_spec t,clopenDiff_spec,tapeMeet_spec]
    tauto
  have l := native_diff_add (packed_law p m) u (borel_meet u v)
    (fun _ t => ((tapeMeet_spec _ _ _).mp t).1)
  rwa [packed_read p _ _ u,packed_read p _ _ (borel_diff_two u (borel_meet u v)),
    packed_read p _ _ (borel_meet u v),b,d] at l

theorem by_rect {P : M.obj → Prop} (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (d : ∀ {Δ : Type u} {W : Ctx M Δ} {g : Δ → M.obj}, V W g → D W (fun t => P (g t)))
    (z : P M.empty)
    (cy : ∀ G, Factors M X Dm I G → ∀ n, P (rect M X I G n))
    (di : ∀ U V, Event (piChart M X Dm I) U → Event (piChart M X Dm I) V →
      M.sub V U → Event (piChart M X Dm I) (ClopenDiff M U V) → P U → P V → P (ClopenDiff M U V))
    (un : ∀ G U, On M M.omega G → (∀ i : N M, Event (piChart M X Dm I) (read M G i.v)) →
      DisjointRoster M G → Joins M G U → Event (piChart M X Dm I) U →
      (∀ i : N M, P (read M G i.v)) → P U)
    (e : Event (piChart M X Dm I) E) : P E := by
  obtain ⟨U,u,rfl⟩ := pi_generated p a e
  let W := Part M X I
  let f := pack M Dm C I
  have v : Internal M f := (pi_stream p I).defn
  have b {T} (t : Native M T) : Event (piChart M X Dm I) (back M W f T) := stream_native (pi_stream p I) t
  refine by_cylinders (P:=fun Y => P (back M W f Y)) (fun k => d (backV v W k)) ?_ ?_ ?_ ?_ U u
  · have q : back M W f M.empty = M.empty := M.ext _ _ fun x =>
      (back_spec v _ _ _).trans (iff_of_false (fun h => M.empty_spec _ h.2) (M.empty_spec x))
    rwa [q]
  · intro n r
    rcases cylinder_rect p I n r with h|⟨G,g,h⟩
    · exact h.symm ▸ z
    exact h.symm ▸ cy G g n
  · intro Y Z y t sub h k
    have eq : back M W f (ClopenDiff M Y Z) = ClopenDiff M (back M W f Y) (back M W f Z) := by
      apply M.ext
      intro x
      simp only [back_spec v,clopenDiff_spec]
      tauto
    rw [eq]
    exact di _ _ (b y) (b t) (fun x m => (back_spec v _ _ _).mpr
      ⟨((back_spec v _ _ _).mp m).1,sub _ ((back_spec v _ _ _).mp m).2⟩)
      (eq ▸ b (borel_diff_two y t)) h k
  intro G t dis h
  let H := tab M M.omega (fun i => back M W f (read M G i))
  have r : On M M.omega H ∧ ∀ i, M.mem i M.omega → read M H i = back M W f (read M G i) :=
    tab_spec _ (backV v W ((V.const G).rd (V.root M)))
  refine un H _ r.1 (fun i => by rw [r.2 _ i.ok];exact b (t.2 _ i.ok)) ?_ ?_
    (b ((actualBorel_sigma M).2.2.2 G t)) (fun i => by rw [r.2 _ i.ok];exact h i)
  · intro i j l x m
    rw [r.2 _ i.ok,r.2 _ j.ok,back_spec v,back_spec v] at m
    exact dis i j l _ ⟨m.1.2,m.2.2⟩
  intro x
  rw [back_spec v,roster_joins t]
  exact ⟨fun ⟨l,i,o⟩ => ⟨i,by rw [r.2 _ i.ok,back_spec v];exact ⟨l,o⟩⟩,
    fun ⟨i,o⟩ => by rw [r.2 _ i.ok,back_spec v] at o; exact ⟨o.1,i,o.2⟩⟩

end IU8101.FO.Probability
