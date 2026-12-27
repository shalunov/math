import PairedScans1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}
variable {v s l r u w A B C : M.obj}

/-- Keep only those letters whose variables lie in D. -/
def Mask (H : GroupCode M) (n v r D : M.obj) :=
  ∃ l, M.Map l n H.carrier ∧ WordValue H l n H.id ∧
    ∀ i, M.mem i n → (M.mem (M.app v i) D → M.app l i = M.app r i) ∧
      (¬ M.mem (M.app v i) D → M.app l i = H.id)

theorem mask_singleton (g : Satisfies G L) (wl : M.atPair L n (M.ordered v s))
    (hn : M.mem n M.omega) (hv : M.Map v n M.omega) (hs : M.sub s n)
    (ha : M.Map A M.omega H.carrier) (hr : M.Map r n H.carrier)
    (letH : Letters M H.inv n v s A r) (i : M.obj)
    (c : Coupled G H x (M.app A i) F K D) :
    Mask H n v r (M.singleton i) := by
  obtain ⟨T,t⟩ := M.relate M.omega G.carrier (push i (push x (M.env G.id)))
    (fun p => (p 0 = p 2 → p 1 = p 3) ∧ (p 0 ≠ p 2 → p 1 = p 4)) (by sets16410)
  change M.Rel M.omega G.carrier T (fun j z => (j = i → z = x) ∧ (j ≠ i → z = G.id)) at t
  obtain ⟨B,m,d⟩ := ZFCModel.select t (fun j _ => by
    by_cases u : j = i
    · exact ⟨_,c.left.base,fun _ => rfl,fun f => (f u).elim⟩
    exact ⟨_,G.unit_mem,fun f => (u f).elim,fun _ => rfl⟩)
  obtain ⟨l,a,ml,j,ev⟩ := eval_exists G hn hv s m
  have id' := g _ _ _ wl hn hv hs _ _ _ m ml j ev
  obtain ⟨u,scan,k⟩ := ev
  obtain ⟨R,b⟩ := M.relate n H.carrier (push v (push i (push r (M.env H.id))))
    (fun p => ∀ j, M.atPair (p 2) (p 0) j →
      (j = p 3 → M.atPair (p 4) (p 0) (p 1)) ∧ (j ≠ p 3 → p 1 = p 5)) (by sets16410)
  change M.Rel n H.carrier R (fun z y => ∀ j, M.atPair v z j →
    (j = i → M.atPair r z y) ∧ (j ≠ i → y = H.id)) at b
  obtain ⟨L',m',j'⟩ := ZFCModel.select b (fun z hz => by
    by_cases e : M.app v z = i
    · exact ⟨_,(hr.2 _ hz).1,fun _ w => ⟨fun _ => (hr.2 _ hz).2,
        fun f => (f ((map_at hv w).symm.trans e)).elim⟩⟩
    exact ⟨_,H.unit_mem,fun _ w => ⟨fun f => (e ((map_at hv w).trans f)).elim,fun _ => rfl⟩⟩)
  have val (z) (hz : M.mem z n) := j' z hz _ (hv.2 _ hz).2
  obtain ⟨w,hw⟩ := word_scan_exists H hn m'
  have sync : Paired G H F K D (M.app u n) (M.app w n) := by
    apply c.scan hn scan hw
    intro z hz
    have f := (letter_iff G hv m ml).mp j _ hz
    have h := (letter_iff H hv ha hr).mp letH _ hz
    have q := d _ (hv.2 _ hz).1
    by_cases e : M.app v z = i
    · rw [← map_at hr ((val z hz).1 e)]
      by_cases s' : M.mem z s
      · exact .inr (.inr ⟨by rw [f.1 s',q.1 e],by rw [h.1 s',e]⟩)
      exact .inr (.inl ⟨(f.2 s').trans (q.1 e),by rw [h.2 s',e]⟩)
    refine .inl ⟨?_,(val _ hz).2 e⟩
    by_cases s' : M.mem z s
    · rw [f.1 s',q.2 e,inverse_identity]
    exact (f.2 s').trans (q.2 e)
  rw [map_at scan.map k,id'] at sync
  have z := hw.map.2 n ((M.mem_succ _ _).mpr (.inr rfl))
  refine ⟨L',m',⟨w,hw,c.reflect z.1 sync ▸ z.2⟩,?_⟩
  intro o ho
  rw [singleton_read]
  exact ⟨fun e => (map_at hr ((val _ ho).1 e)).symm,(val _ ho).2⟩

end IU1796.Lower
