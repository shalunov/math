import SharpActualEMCrossOrdinal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A K C E S W D F T b c a : V.obj}

/-- A simultaneous internal read bound exists for both truth tables. -/
theorem sharp_actual_em_cross_read_bound_exists (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A K C E S) (g : sharpEMTicketFrame V A W D F T)
    (kw : V.sub K W) (cc : V.mem c G.C) (am : V.Map a V.omega K) :
    ∃ m, V.mem m V.omega ∧ ∀ z, V.Map z V.omega K →
      (∀ h, V.mem h m → V.app a h = V.app z h) →
      (V.atPair S c a ↔ V.atPair S c z) ∧ (V.atPair T c a ↔ V.atPair T c z) := by
  obtain ⟨m,mw,read⟩ := sharp_actual_em_internal_prefix_decoder G cc
  exact ⟨m,mw,fun z zm same => ⟨(read _ _ _ _ _ f).2 a z am zm same,
    (read _ _ _ _ _ g).2 a z (sharp_em_map_widen am kw) (sharp_em_map_widen zm kw) same⟩⟩

private theorem emCrossReadPad {m : V.obj} (am : V.Map a V.omega K) (ak : V.mem A K)
    (mw : V.mem m V.omega) :
    ∃ z, V.Map z V.omega K ∧ (∀ h, V.mem h m → V.app a h = V.app z h) ∧
      ∀ h, V.mem h V.omega → ¬ V.mem h m → V.app z h = A := by
  obtain ⟨r,rel⟩ := V.relate V.omega K (push m (push a (V.env A)))
    (fun s => (V.mem (s 0) (s 2) → V.atPair (s 3) (s 0) (s 1)) ∧
      (¬ V.mem (s 0) (s 2) → s 1 = s 4)) (by int16410)
  change V.Rel V.omega K r (fun h x => (V.mem h m → V.atPair a h x) ∧
    (¬ V.mem h m → x = A)) at rel
  obtain ⟨z,zm,read⟩ := select rel (fun h hw => by
    by_cases hm : V.mem h m
    · exact ⟨_,(am.2 _ hw).1,fun _ => (am.2 _ hw).2,fun no => (no hm).elim⟩
    · exact ⟨A,ak,fun hit => (hm hit).elim,fun _ => rfl⟩)
  exact ⟨z,zm,fun h hm => map_at am ((read h (V.omega_ord.1 _ mw _ hm)).1 hm),
    fun h hw => (read h hw).2⟩

private theorem emCrossReadRank (G : SharpEMDecoder V)
    (fail : ¬ sharpEMCrossSegment V A K G.C S T (V.succ b)) :
    ∃ a c, V.Map a V.omega K ∧ sharpEMFixedPart V A b a V.omega ∧
      V.mem c G.C ∧ ¬ (V.atPair S c a ↔ V.atPair T c a) ∧
      ∀ d z, V.mem d G.C → V.mem (V.app G.K d) (V.app G.K c) →
        V.Map z V.omega K → sharpEMFixedPart V A b z V.omega →
        (V.atPair S d z ↔ V.atPair T d z) := by
  let env := push G.C (push G.K (push K (push A (push (V.succ b)
    (push S (push T (V.env V.omega)))))))
  obtain ⟨X,cut⟩ := V.cut V.omega env
    (fun r => ∃ c a, V.mem c (r 1) ∧ V.atPair (r 2) c (r 0) ∧ V.Map a (r 8) (r 3) ∧
      (∀ h x, V.mem h (r 8) → V.atPair a h x → x = r 4 ∨ V.mem x (r 5)) ∧
      ¬ (V.atPair (r 6) c a ↔ V.atPair (r 7) c a))
    (by repeat first | apply D.graph | apply D.atom | apply D.atPair | apply D.equal
                     | apply D.both | apply D.either | apply D.iff | apply D.neg
                     | apply D.imp | apply D.some | apply D.every)
  have read (k) : V.mem k X ↔ V.mem k V.omega ∧
      ∃ c a, V.mem c G.C ∧ V.atPair G.K c k ∧ V.Map a V.omega K ∧
        sharpEMFixedPart V A b a V.omega ∧ ¬ (V.atPair S c a ↔ V.atPair T c a) := by
    refine (cut k).trans (and_congr Iff.rfl ?_)
    constructor
    · rintro ⟨c,a,cc,ck,am,row,no⟩
      exact ⟨c,a,cc,ck,am,fun h hw => row h _ hw (am.2 _ hw).2,no⟩
    · rintro ⟨c,a,cc,ck,am,row,no⟩
      refine ⟨c,a,cc,ck,am,fun h x hw hx => ?_,no⟩
      rw [← map_at am hx]
      exact row _ hw
  have witness (d z) (dc : V.mem d G.C) (zm : V.Map z V.omega K)
      (row : sharpEMFixedPart V A b z V.omega) (no : ¬ (V.atPair S d z ↔ V.atPair T d z)) :
      V.mem (V.app G.K d) X :=
    (read _).mpr ⟨(G.rank.2 _ dc).1,d,z,dc,(G.rank.2 _ dc).2,zm,row,no⟩
  have ne : X ≠ V.empty := by
    intro eq
    apply fail
    exact fun a am row c cc => Classical.byContradiction fun no =>
      V.laws.empty_spec _ (eq ▸ witness c a cc am row no)
  obtain ⟨k,kx,least⟩ := V.laws.foundation X ne
  obtain ⟨_,c,a,cc,ck,am,row,no⟩ := (read _).mp kx
  exact ⟨a,c,am,row,cc,no,fun d z dc lt zm low =>
    Classical.byContradiction fun bad => least _ (map_at G.rank ck ▸ lt) (witness d z dc zm low bad)⟩

/-- Choose a least-rank disagreement and fill its unused tail with A.
Every simultaneous read bound for this assignment must include b,
since deleting all occurrences of b restores the earlier segment. -/
theorem sharp_actual_em_cross_read_bound (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A K C E S) (g : sharpEMTicketFrame V A W D F T)
    (kw : V.sub K W) (ak : V.mem A K) (old : sharpEMCrossSegment V A K G.C S T b)
    (fail : ¬ sharpEMCrossSegment V A K G.C S T (V.succ b)) :
    ∃ a c, V.Map a V.omega K ∧
      (∀ h, V.mem h V.omega → V.app a h = A ∨ V.mem (V.app a h) (V.succ b)) ∧
      V.mem c G.C ∧ ¬ (V.atPair S c a ↔ V.atPair T c a) ∧
      (∀ d z, V.mem d G.C → V.mem (V.app G.K d) (V.app G.K c) → V.Map z V.omega K →
        (∀ h, V.mem h V.omega → V.app z h = A ∨ V.mem (V.app z h) (V.succ b)) →
        (V.atPair S d z ↔ V.atPair T d z)) ∧
      ∀ m, V.mem m V.omega → (∀ z, V.Map z V.omega K →
        (∀ h, V.mem h m → V.app a h = V.app z h) →
        (V.atPair S c a ↔ V.atPair S c z) ∧ (V.atPair T c a ↔ V.atPair T c z)) →
        ∃ h, V.mem h m ∧ V.app a h = b := by
  obtain ⟨u,c,um,up,cc,no,lower⟩ := emCrossReadRank G fail
  obtain ⟨n,nw,read⟩ := sharp_actual_em_cross_read_bound_exists G f g kw cc um
  obtain ⟨a,am,same,pad⟩ := emCrossReadPad um ak nw
  have row : sharpEMFixedPart V A b a V.omega := by
    intro h hw
    by_cases hn : V.mem h n
    · rw [← same h hn]
      exact up h hw
    exact .inl (pad h hw hn)
  have diff : ¬ (V.atPair S c a ↔ V.atPair T c a) := by
    obtain ⟨left,right⟩ := read a am same
    exact fun agree => no (left.trans (agree.trans right.symm))
  refine ⟨a,c,am,row,cc,diff,lower,?_⟩
  intro m mw bound
  apply Classical.byContradiction
  intro missing
  obtain ⟨z,zm,head,tail⟩ := emCrossReadPad am ak mw
  have earlier (h) (hw : V.mem h V.omega) : V.app z h = A ∨ V.mem (V.app z h) b := by
    by_cases hm : V.mem h m
    · rw [← head h hm]
      exact (row h hw).imp_right fun hit => ((V.mem_succ _ _).mp hit).resolve_right
        (fun e => missing ⟨h,hm,e⟩)
    exact .inl (tail h hw hm)
  obtain ⟨left,right⟩ := bound z zm head
  exact diff (left.trans ((old z zm earlier c cc).trans right.symm))

end IU13B2.Dyadic.InternalTree.Loom
