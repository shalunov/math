import IU882Graphs
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-- The row splitter uses each internal tape coordinate exactly once. -/
theorem cp_onto (n : N M) : ∃ i j, cp i j = n := by
  apply D.ind (r:=fun m => ∃ i j, cp i j = m) _ ⟨0,0,by simp [cp]⟩ _ n
  · fd
  · rintro _ ⟨i,j,rfl⟩
    rcases casesN i with rfl|⟨k,rfl⟩
    · exact ⟨S j,0,by simp only [cp,p0,zp,ts,ps]⟩
    · exact ⟨k,S j,by simp only [cp,sp,ps]⟩
theorem split_all (n : N M) : cp (lo n) (hi n) = n := by
  obtain ⟨i,j,rfl⟩ := cp_onto n
  rw [lo_cp,hi_cp]

theorem pair_bound {X Y x y} (hx : M.mem x X) (hy : M.mem y Y) :
    M.mem (M.ordered x y) (M.power (M.power (M.sUnion (M.pair X Y)))) := by
  let s := M.sUnion (M.pair X Y)
  have a : M.mem x s := (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),hx⟩
  have b : M.mem y s := (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),hy⟩
  apply (M.power_spec _ _).mpr
  intro t ht
  apply (M.power_spec _ _).mpr
  rcases (M.pair_spec _ _ _).mp ht with rfl|rfl
  · intro z hz
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;> exact a
  · intro z hz
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
    · exact a
    · exact b

theorem arrays_spec (I g) : M.mem g (Arrays M I) ↔ Maps M I (Deg M) g := by
  apply collect_spec
  let B := M.power (M.power (M.sUnion (M.pair I (Deg M))))
  obtain ⟨a,e⟩ := sep (M.power B) (p:=Maps M I (Deg M)) (by unfold Maps GraphOn; iq)
  refine ⟨a,fun f => (e f).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  apply (M.power_spec _ _).mpr
  intro t ht
  obtain ⟨i,hi,rfl⟩ := (h.1 _).mp ht
  exact pair_bound hi (h.2 _ hi)

def coord (b : M.obj) (z : Real M) (i : M.obj) :=
  degree (join (view M (read M b i)) (row z (asN M i)))

theorem output_graph (I b : M.obj) (z : Real M) :
    GraphOn M I (output I b z) (coord b z) := by
  have h := replace I ((V.root M).ord (show V (base M) (coord b z) from by unfold coord; iq))
  exact collect_spec _ h

theorem output_mem (I b : M.obj) (z : Real M) :
    M.mem (output I b z) (Arrays M I) := by
  apply (arrays_spec _ _).mpr
  have g := output_graph I b z
  refine ⟨fun t => (g t).trans ⟨?_,?_⟩,fun i hi => ?_⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,by rw [at_read g hi]⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,by rw [at_read g hi]⟩
  · rw [at_read g hi]
    exact (deg_spec _).mpr ⟨_,rfl⟩

theorem output_read {I b i} {z : Real M} (hi : M.mem i I) :
    read M (output I b z) i = degree (join (view M (read M b i)) (row z (asN M i))) :=
  at_read (output_graph I b z) hi

theorem output_actual {I b} {i : N M} {z a : Real M} (hi : M.mem i.v I)
    (ha : read M b i.v = a.v) :
    read M (output I b z) i.v = degree (join a (row z i)) := by
  rw [output_read hi,ha,view_eq,asN_v]

theorem output_eq {x y : Real M} (h : E0 x y) (I b) : output I b x = output I b y := by
  have e : coord b x = coord b y := funext fun _ => (h.rows _).translate _
  apply M.ext
  intro z
  rw [output_graph,output_graph,e]

theorem vOutput {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} (I b) (h : RV A x) :
    V A (fun t => output I b (x t)) := by
  apply V.spec (r:=fun t g => GraphOn M I g (coord b (x t)))
  · unfold GraphOn coord
    apply D.all
    apply D.iff ((V.last _).mem (V.last _).up)
    apply D.ex
    apply D.and ((V.last _).mem (V.const _))
    apply V.eq (V.last _).up
    exact (V.last _).ord (V.degree ((RV.view ((V.const b).rd (V.last _))).join
      (vRow h.up.up.up (Num.norm (V.last _)))))
  · exact fun t g => ⟨fun k => M.ext _ _ fun z => (k z).trans (output_graph I b (x t) z).symm,
      by rintro rfl; exact output_graph _ _ _⟩

theorem random_graph (I b : M.obj) : ∃ f, Maps M (Q M) (Arrays M I) f ∧
    ∀ z, read M f (cls z) = output I b z :=
  descend _ (output I b) (vOutput I b) (output_mem I b) (fun _ _ h => output_eq h I b)

end IU882
