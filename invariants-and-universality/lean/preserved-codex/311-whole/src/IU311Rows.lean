import IU311Whole
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000


variable {I ar L e l n a b s w j k : M.obj}

/-- A graph in the model, with one value at each finite subset of Cantor space.
The graph is obtained by separation, even for a constant cell. -/
def blockDomain (M : Model.{u}) := cut M (M.power (Cantor M)) (Small M)

theorem block_domain (F : M.obj) : M.mem F (blockDomain M) ↔ Win M F := by
  rw [blockDomain,mem_cut _ (dSmall (V.root M)),M.power_spec]
  exact and_comm

theorem block_table (fam : Family M I ar L (Xh M)) (cp : Copy M e l)
    (sec : Sections M I ar L e) (hc : Cell M I ar n a b) :
    ∃ p, On M (blockDomain M) p ∧ ∀ F, Win M F →
      Xh M (read M p F) ∧ (∀ w, M.mem w (read M p F) ↔ Block M I ar L e n a b F w) ∧
      (Varies M L e n a b → X M (read M p F)) := by
  obtain ⟨p,hp,he⟩ := map_exists (blockDomain M)
    (f:=fun F => cut M (Cantor M) (Block M I ar L e n a b F))
    (by apply vCut (V.const _); apply cellBlockD <;> obj311)
  refine ⟨p,hp,?_⟩
  intro F hf
  obtain ⟨B,hb,hB⟩ := block_countable fam cp hc hf
    (fun w hw => ((sec _ _ _ hc).1 F (win_xh hf) w).mpr ⟨F,hf.1,fun _ h => h,hw⟩)
  have eq : read M p F = B := by
    rw [he _ ((block_domain F).mpr hf)]
    apply M.ext
    intro w
    rw [mem_cut _ (by apply cellBlockD <;> obj311)]
    exact ⟨fun h => (hB _).mpr h.2,fun h => ⟨hb.sub _ h,(hB _).mp h⟩⟩
  rw [eq]
  refine ⟨hb,hB,?_⟩
  intro hv
  obtain ⟨C,hc',hC⟩ := (sec _ _ _ hc).2.2.1 hv F hf.1 hf.2
  have bc : B = C := M.ext B C fun w => (hB w).trans (hC w).symm
  rwa [bc]

def Row (M : Model.{u}) (L e j s w : M.obj) :=
  M.mem w (read M (read M L j) (unary M (read M e s)))

def RowBlock (M : Model.{u}) (I ar L e j F w : M.obj) :=
  Support M I ar L e w F ∧ ∃ s, Xh M s ∧ Row M L e j s w

theorem single_cell (hj : M.mem j I) (aj : read M ar j = (1 : N M).v) :
    Cell M I ar (1 : N M).v (unary M j) (1 : N M).v := by
  refine ⟨⟨(1 : N M).ok,(unary_spec j).1,?_⟩,fun _ h => h,?_⟩
  · intro i hi
    rw [(unary_spec j).2 _ hi]
    exact ⟨hj,aj⟩
  · intro he
    have h : M.mem M.empty (1 : N M).v := (mem_succ 0 _).mpr (.inr rfl)
    rw [he] at h
    exact M.empty_spec _ h

theorem single_emits :
    Emits M L e (1 : N M).v (unary M j) (1 : N M).v s w ↔ Row M L e j s w := by
  constructor
  · intro h
    have h0 : M.mem M.empty (1 : N M).v := (mem_succ 0 _).mpr (.inr rfl)
    have hit := (h _ h0).mp h0
    rwa [(unary_spec j).2 _ h0] at hit
  · intro hit i hi
    rw [(unary_spec j).2 _ hi]
    exact ⟨fun _ => hit,fun _ => hi⟩

theorem single_block {F : M.obj} :
    Block M I ar L e (1 : N M).v (unary M j) (1 : N M).v F w ↔ RowBlock M I ar L e j F w := by
  unfold Block RowBlock
  simp only [single_emits]

theorem row_free (sec : Sections M I ar L e) (hj : M.mem j I) (aj : read M ar j = (1 : N M).v)
    (hs : Xh M s) : Row M L e j s w ↔
      ∃ F, Small M F ∧ M.sub F s ∧ RowBlock M I ar L e j F w := by
  simpa only [single_block,single_emits] using (sec _ _ _ (single_cell hj aj)).1 s hs w

theorem row_intersection (sec : Sections M I ar L e)
    (hj : M.mem j I) (aj : read M ar j = (1 : N M).v)
    (hk : M.mem k I) (ak : read M ar k = (1 : N M).v)
    {t u : M.obj} (hs : Xh M s) (ht : Xh M t)
    (hu : ∀ r, M.mem r u ↔ M.mem r s ∧ M.mem r t) :
    Row M L e j s w ∧ Row M L e k t w ↔ Row M L e j u w ∧ Row M L e k u w := by
  simpa only [single_emits] using
    (sec _ _ _ (single_cell hj aj)).2.2.2.2 _ _ _ (single_cell hk ak) s t u hs ht hu w

theorem row_infinite (sec : Sections M I ar L e)
    (hj : M.mem j I) (aj : read M ar j = (1 : N M).v)
    (hv : ∃ s t w, Xh M s ∧ Xh M t ∧ Row M L e j s w ∧ ¬ Row M L e j t w)
    {F : M.obj} (hf : Win M F) :
    ∃ B, X M B ∧ ∀ w, M.mem w B ↔ RowBlock M I ar L e j F w := by
  have h : Varies M L e (1 : N M).v (unary M j) (1 : N M).v := by
    simpa only [Varies,single_emits] using hv
  simpa only [single_block] using (sec _ _ _ (single_cell hj aj)).2.2.1 h F hf.1 hf.2

end IU311Internal
