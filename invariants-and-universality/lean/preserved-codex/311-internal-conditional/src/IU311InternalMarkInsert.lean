import IU311InternalMarkCodec

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 5800

variable {d a n t t' layout x : M.obj}

theorem insert_colored {i v : M.obj}
    (mark : ColoredMark M d n t' layout a x)
    (inD : M.mem i d) (unused : ¬ M.mem i a) (vr : M.mem v (Cantor M))
    (fresh : ¬ M.mem v (Values M x)) (col : Col M n t' v (read M layout i)) :
    ∃ b y, ColoredMark M d n t' layout b y ∧ M.sub a b ∧ M.sub x y ∧
      M.mem i b ∧ M.mem (M.ordered i v) y := by
  let c := M.singleton i
  have cm (j) : M.mem j c ↔ j = i := by
    exact ⟨fun h => ((M.pair_spec _ _ _).mp h).elim id id,
      fun e => (M.pair_spec _ _ _).mpr (.inl e)⟩
  have small : Small M c := by
    have eq : adjoin M M.empty i = c := M.ext _ _ fun j =>
      (adjoin_iff _ _ _).trans ((or_iff_right (M.empty_spec j)).trans (cm j).symm)
    rw [← eq]
    exact (small_empty M).add i
  obtain ⟨z,hz,ez⟩ := map_exists c (V.const v)
  have good : Filled M n t' c layout (Values M x) z := by
    refine ⟨⟨hz,fun j hj => by rw [ez _ hj]; exact vr⟩,fun j k hj hk _ => ?_,fun j hj => ?_⟩
    · exact ((cm _).mp hj).trans ((cm _).mp hk).symm
    · rw [ez _ hj,(cm _).mp hj]
      exact ⟨col,fresh⟩
  refine ⟨plusSet M a c,plusSet M x z,filled_extends_mark mark small (fun j hj => ((cm _).mp hj).symm ▸ inD)
    (fun j ja jc => unused (((cm _).mp jc) ▸ ja)) good,
    fun _ h => (plus_mem _ _ _ _).mpr (.inl h),fun _ h => (plus_mem _ _ _ _).mpr (.inl h),
    (plus_mem _ _ _ _).mpr (.inr ((cm _).mpr rfl)),(plus_mem _ _ _ _).mpr (.inr ?_)⟩
  have h := (cm i).mpr rfl
  exact (hz _).mpr ⟨i,h,by rw [ez _ h]⟩

theorem fill_required_slot {g i : M.obj}
    (hg : Bank M g) (ht : Vector M n t) (occ : Occupied M n t d layout)
    (mark : ColoredMark M d n (act M (build M g) n t) layout a x) (inD : M.mem i d) :
    ∃ b y, ColoredMark M d n (act M (build M g) n t) layout b y ∧
      M.sub a b ∧ M.sub x y ∧ M.mem i b := by
  by_cases e : M.mem i a
  · exact ⟨a,x,mark,fun _ h => h,fun _ h => h,e⟩
  obtain ⟨D,hD,hReal,hcol⟩ := (occ _ inD).1.resolve_left (occ _ inD).2
  let w : Win M D := ⟨hD,hReal⟩
  obtain ⟨j,_,fresh⟩ := hg.fresh w 0 ((M.power_spec _ _).mpr (empty_sub M.omega)) 0
    (finite_values mark.small mark.array)
  obtain ⟨b,y,c,ab,xy,hit,_⟩ := insert_colored mark inD e (hg.real _ w 0 j) fresh
    ((point_column hg ht w 0 j).mpr hcol)
  exact ⟨b,y,c,ab,xy,hit⟩

theorem place_required_value {g v : M.obj}
    (hg : Bank M g) (ht : Vector M n t) (rich : Rich M d layout)
    (covers : ∀ c, Shape M n t c → c ≠ M.empty → ∃ i, M.mem i d ∧ read M layout i = c)
    (mark : ColoredMark M d n (act M (build M g) n t) layout a x)
    (seen : Seen M n (act M (build M g) n t) v) :
    ∃ b y, ColoredMark M d n (act M (build M g) n t) layout b y ∧
      M.sub a b ∧ M.sub x y ∧ M.mem v (Values M y) := by
  by_cases e : M.mem v (Values M x)
  · exact ⟨a,x,mark,fun _ h => h,fun _ h => h,e⟩
  let nT := act M (build M g) n t
  let col := cut M n (fun j => M.mem v (read M nT j))
  have actual : Col M n nT v col := fun j => mem_cut _ (by obj311) j
  obtain ⟨j,hj,has⟩ := seen
  have colNE : col ≠ M.empty := fun eq => M.empty_spec j (eq ▸ (actual j).mpr ⟨hj,has⟩)
  rw [(act_spec _ _ _).2 _ hj,(build_spec _).2 _ (ht.2 j hj),batch_spec hg] at has
  obtain ⟨D,hD,_,k,l,rfl⟩ := has
  obtain ⟨i,hi,ic⟩ := covers _ (.inr ⟨D,hD.1,hD.2,(point_column hg ht hD k l).mp actual⟩) colNE
  obtain ⟨q,hq,un,qc⟩ := rich i hi a mark.small
  have c : Col M n nT (point M g D k l) (read M layout q) := by rw [qc,ic]; exact actual
  obtain ⟨b,y,new,ab,xy,hb,hv⟩ := insert_colored mark hq un (hg.real _ hD k l) e c
  exact ⟨b,y,new,ab,xy,(mem_values _ _).mpr ⟨hg.real _ hD k l,q,hv⟩⟩

theorem empty_colored (d n t' layout : M.obj) : ColoredMark M d n t' layout M.empty M.empty := by
  have e : On M M.empty M.empty := fun z =>
    ⟨fun h => (M.empty_spec _ h).elim,fun ⟨i,h,_⟩ => (M.empty_spec i h).elim⟩
  exact ⟨small_empty M,empty_sub _,⟨e,fun i h => (M.empty_spec i h).elim⟩,
    fun i _ h => (M.empty_spec i h).elim,fun i h => (M.empty_spec i h).elim⟩

theorem dColoredMark {Γ : Type u} {A : Ctx M Γ} {d n t s a x : Γ → M.obj}
    (hd : V A d) (hn : V A n) (ht : V A t) (hs : V A s) (ha : V A a) (hx : V A x) :
    D A (fun v => ColoredMark M (d v) (n v) (t v) (s v) (a v) (x v)) := by
  have inj : D A (fun t => Injects M (a t) (x t)) := by
    unfold Injects
    apply D.all
    apply D.all
    apply D.imp ((V.last A).up.mem ha.up.up)
    apply D.imp ((V.last A.up).mem ha.up.up)
    exact ((hx.up.up.rd (V.last A).up).eq (hx.up.up.rd (V.last A.up))).imp
      ((V.last A).up.eq (V.last A.up))
  have col : D A (fun v => ∀ i, M.mem i (a v) →
      Col M (n v) (t v) (read M (x v) i) (read M (s v) i)) := by
    unfold Col
    apply D.all
    apply D.imp ((V.last A).mem ha.up)
    apply D.all
    exact ((V.last _).mem (hs.up.up.rd (V.last A).up)).iff
      (((V.last _).mem hn.up.up).and ((hx.up.up.rd (V.last A).up).mem (ht.up.up.rd (V.last _))))
  exact ((dSmall ha).and ((dSub ha hd).and ((dArray ha hx).and (inj.and col)))).congr fun _ =>
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.small,h.slots,h.array,h.injective,h.color⟩⟩

end IU311Internal

#print axioms IU311Internal.fill_required_slot
#print axioms IU311Internal.place_required_value
