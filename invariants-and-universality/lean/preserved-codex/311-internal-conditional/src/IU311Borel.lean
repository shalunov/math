import IU311Decode
import IU311Printed
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

def Covers (M : Model.{u}) (n : N M) (d e : M.obj) :=
  ∀ x, M.mem x d → ∃ y, M.mem y e ∧ Near M n x y

/-- Continuity on a finite union of singleton paths in Cantor space.
This is a property only of the primitive raw parametrizations. -/
def PoolContinuous (M : Model.{u}) (g : M.obj) :=
  ∀ d, Win M d → ∀ k j n : N M, ∃ m : N M, ∀ e, Win M e →
    Covers M m d e → Covers M m e d → Near M n (point M g d k j) (point M g e k j)

variable {g p q : M.obj}

theorem channel {w : N M} (n : N M) :
    ∃ m, n < m ∧ ∀ i : N M, i < lo w → indexAt w i < m := by
  suffices ∀ l : N M, ∃ m, n < m ∧ ∀ i : N M, i < l → indexAt w i < m from this _
  intro l
  apply D.ind (r:=fun l => ∃ m, n < m ∧ ∀ i : N M, i < l → indexAt w i < m)
    _ ⟨_,next _,fun i hi => (lt0 _ hi).elim⟩ _ l
  · repeat' first | with_reducible apply numIndex | step311
  rintro i ⟨m,hm,h⟩
  rcases split_lt (indexAt w i) m with a|a
  · refine ⟨m,hm,fun j hj => ?_⟩
    rcases ltS.mp hj with rfl|b
    · exact a
    · exact h j b
  · have b := llt a (next _)
    refine ⟨_,trans hm b,fun j hj => ?_⟩
    rcases ltS.mp hj with rfl|c
    · exact next _
    · exact trans (h j c) b

theorem real_not_blank {r : M.obj} (h : M.mem r (Cantor M)) : r ≠ blank M :=
  fun e => blank_invalid M (e ▸ h)

theorem digit_bit (p : M.obj) (i k : N M) (h : M.mem (read M p i.v) (Cantor M)) :
    Digit M p i (S k) ↔ M.mem k.v (read M p i.v) := by
  rw [Digit,and_iff_right (real_not_blank h),or_iff_right (sn k)]
  exact ⟨fun ⟨l,e,hl⟩ => by rwa [← pred_s k,e,pred_s l],fun h => ⟨_,rfl,h⟩⟩

theorem cover_from_prefix (hq : Pad M q) {w n m : N M} (hn : n < m)
    (hw : ∀ i : N M, i < lo w → indexAt w i < m) (hpq : Prefix M m p q) :
    Covers M n (decode M p w) (decode M q w) := by
  intro x hx
  obtain ⟨hc,i,hi,rfl⟩ := (decode_iff _ _ _).mp hx
  have hi' := hw i hi
  have hz : (0 : N M) < m := by
    rcases split_lt n 0 with e|e
    · exact (lt0 _ e).elim
    · exact llt e hn
  have pres := (hpq _ _ hi' hz).mp ⟨real_not_blank hc,.inl rfl⟩
  have he := ((letter_iff _ _).mp (hq.2 _ (indexAt w i).ok)).resolve_right pres.1
  refine ⟨_,(decode_iff _ _ _).mpr ⟨he,i,hi,rfl⟩,fun k hk => ?_⟩
  rw [← digit_bit _ _ _ hc,← digit_bit _ _ _ he]
  exact hpq _ _ hi' (llt (Sle.mpr hk) hn)

theorem digit_open (hg : Bank M g) (cg : PoolContinuous M g)
    (i j : N M) (hp : Pad M p) (hd : Digit M (stream M g p) i j) :
    ∃ n : N M, ∀ q, Pad M q → Prefix M n p q → Digit M (stream M g q) i j := by
  have he (q : M.obj) : M.mem (read M (stream M g q) i.v) (Cantor M) := by
    rw [(stream_spec _ _).2]
    exact hg.real _ (decode_fin _ _) _ _
  rcases casesN j with rfl|⟨k,rfl⟩
  · exact ⟨0,fun q _ _ => ⟨real_not_blank (he q),.inl rfl⟩⟩
  obtain ⟨n,hn⟩ := cg _ (decode_fin p (lo i)) (lo (hi i)) (hi (hi i)) (S k)
  obtain ⟨m,hm,hw⟩ := channel (w:=lo i) n
  refine ⟨m,fun q hq pq => ?_⟩
  have a := hn _ (decode_fin q _) (cover_from_prefix hq hm hw pq)
    (cover_from_prefix hp hm hw (fun a b ha hb => (pq a b ha hb).symm))
  rw [digit_bit _ _ _ (he p),(stream_spec _ _).2] at hd
  rw [digit_bit _ _ _ (he q),(stream_spec _ _).2]
  exact (a k (next _)).mp hd


def leaf (M : Model.{u}) (g : M.obj) (i : N M) :=
  cut M (Pads M) fun p => Digit M (stream M g p) (lo i) (hi i)

theorem mem_leaf (g : M.obj) (i : N M) (p : M.obj) :
    M.mem p (leaf M g i) ↔ M.mem p (Pads M) ∧ Digit M (stream M g p) (lo i) (hi i) := by
  unfold leaf Digit
  exact mem_cut _ (by repeat' first | with_reducible apply vStream | step311) _

theorem leaf_open (hg : Bank M g) (cg : PoolContinuous M g) (i : N M) :
    OpenPads M (leaf M g i) := by
  refine ⟨fun p hp => ((mem_leaf _ _ _).mp hp).1,fun p hp => ?_⟩
  obtain ⟨h,h'⟩ := (mem_leaf _ _ _).mp hp
  obtain ⟨n,hn⟩ := digit_open hg cg _ _ ((mem_pads _ _).mp h) h'
  exact ⟨n,fun q hq hpr => (mem_leaf _ _ _).mpr ⟨(mem_pads _ _).mpr hq,hn _ hq hpr⟩⟩

theorem roots_inside (M : Model.{u}) : ∃ r, On M M.omega r ∧ Graph (fun i : N M => i) r ∧
    Inside (fun i : N M => i) ∧ ∀ i : N M, read M r i.v = i.v := by
  obtain ⟨r,hr,he⟩ := map_exists M.omega (V.root M)
  have h : Graph (fun i : N M => i) r := by
    intro t
    rw [hr]
    exact ⟨fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,by rwa [he _ hi] at e⟩,
      fun ⟨i,e⟩ => ⟨i.v,i.ok,by rw [he _ i.ok]; exact e⟩⟩
  exact ⟨_,hr,h,⟨_,h⟩,fun i => he _ i.ok⟩

theorem actual_borel (hg : Bank M g) (cg : PoolContinuous M g) :
    BorelLift M (build M g) (lift M g) := by
  obtain ⟨r,hr,_,_,er⟩ := roots_inside M
  obtain ⟨z,hz,ez⟩ := map_exists M.omega (V.const M.empty)
  obtain ⟨b,hb,eb⟩ := map_exists M.omega (f:=fun i => leaf M g (asN M i))
    (by unfold leaf Digit; repeat' first | with_reducible apply vStream | step311)
  have empty_ord : M.Ordinal M.empty := (family_empty M (Xh M)).1
  refine ⟨(lift_spec hg).1,(lift_spec hg).2,z,b,z,z,r,hz,hz,hr,hz,hb,fun i => ?_,fun i j => ?_⟩
  · rw [ez _ i.ok,eb _ i.ok,asN_v]
    exact ⟨empty_ord,(leaf_open hg cg i).1,.inl ⟨rfl,leaf_open hg cg i⟩⟩
  · refine ⟨cp i j,er _,fun p hp => ?_⟩
    have h := tab_spec (Pads M) (f:=stream M g) (vStream (V.const _) (V.root _))
    rw [lift,h.2 _ ((mem_pads _ _).mpr hp),eb _ (cp i j).ok,asN_v,mem_leaf,
      and_iff_right ((mem_pads _ _).mpr hp),lo_cp,hi_cp]

/-- Conditional geometric construction. Its hypotheses concern a raw
Cantor bank only. They contain no prescribed operation or copy. -/
theorem geometric_copy (hg : Bank M g) (cg : PoolContinuous M g) :
    Copy M (build M g) (lift M g) :=
  ⟨(build_spec _).1,build_injective hg,fun _ hs => build_X hg hs,actual_borel hg cg,
    fun _ _ _ ht => shape_preserved hg ht⟩

theorem act_input {e l n t : M.obj} (h : Copy M e l) (ht : Vector M n t)
    (hi : Injects M n t) : Input M n (act M e n t) := by
  obtain ⟨ha,he⟩ := act_spec e n t
  refine ⟨ha,fun i j h1 h2 eq => ?_,fun i h1 => ?_⟩
  · rw [he _ h1,he _ h2] at eq
    exact hi _ _ h1 h2 (h.2.1 _ _ ((mem_setsH _ _).mpr (ht.2 i h1))
      ((mem_setsH _ _).mpr (ht.2 j h2)) eq)
  · rw [he _ h1]
    exact h.2.2.1 _ (ht.2 i h1)

end IU311Internal
