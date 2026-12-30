import RR.ModelTickets

/-! The nested observation in a model. One certificate displays two finite
oracle guesses, an inner transcript for every answer used in the outer
transcript, and the observed word. The model supplies all length bounds. -/

open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.SimulationInternal
universe u
variable {M : Model.{u}}
open Classical Computes IU8114.Finite RR.Internal.Joint
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500
variable {f R s u y W : Real M} {i a n v b d z t q w : N M}

private def Inner (f : Real M) (v b d : N M) :=
  ∀ j, j < d → ev (ev j) < lo v ∧ bit (sample b) (ev j) = bit f j ∧
    bit (sample b) (S (ev j)) = bit (sample v) (ev (ev j))

private def Outer (i v b z d t q : N M) :=
  ∀ j, j < lo t → ev (S (ev j)) < lo v ∧
    bit (sample z) (S (ev j)) = bit (sample v) (ev (S (ev j))) ∧
    lo (look q j) ≤ d ∧ Verified (sample b) (look q j) ∧
    Row (look q j) i j (bit (sample z) (ev j))

private def Covers (v w : N M) :=
  ∀ j, j < lo w → S (ev j) < lo v ∧ bit (sample v) (S (ev j)) = IU823FO.bool (look w j)

private def Valid (f : Real M) (i a n v c : N M) :=
  let b := lo c
  let z := lo (hi c)
  let d := lo (hi (hi c))
  let t := lo (hi (hi (hi c)))
  let q := lo (hi (hi (hi (hi c))))
  let k := lo (hi (hi (hi (hi (hi c)))))
  let w := hi (hi (hi (hi (hi (hi c)))))
  Inner f v b d ∧ Outer i v b z d t q ∧ Covers v w ∧
    Verified (sample z) t ∧ Row t a (cp n k) (cp 1 w)

private theorem innerPC {v b d : Fn M} (hv : Computes (bit f) v) (hb : Computes (bit f) b)
    (hd : Computes (bit f) d) : Check (bit f) (fun j => Inner f (v j) (b j) (d j)) := by
  unfold Inner
  apply checkEvery _ hd
  have e := (ident (o:=bit f)).right.add ident.right
  have ee := e.add e
  exact (Check.lt ee (hv.ap ident.left).left).both
    ((Check.eq (samplePC (hb.ap ident.left) e) ((Computes.self (bitIn f)).ap ident.right)).both
      (Check.eq (samplePC (hb.ap ident.left) e.succ) (samplePC (hv.ap ident.left) ee)))

private theorem outerPC {v b z d t q : Fn M} (i : N M)
    (hv : Computes (bit f) v) (hb : Computes (bit f) b) (hz : Computes (bit f) z)
    (hd : Computes (bit f) d) (ht : Computes (bit f) t) (hq : Computes (bit f) q) :
    Check (bit f) (fun j => Outer i (v j) (b j) (z j) (d j) (t j) (q j)) := by
  unfold Outer
  apply checkEvery _ ht.left
  have e := (ident (o:=bit f)).right.add ident.right
  have ee := e.succ.add e.succ
  have r := (hq.ap ident.left).look ident.right
  exact (Check.lt ee (hv.ap ident.left).left).both
    ((Check.eq (samplePC (hz.ap ident.left) e.succ) (samplePC (hv.ap ident.left) ee)).both
      ((Check.le r.left (hd.ap ident.left)).both ((table_check (hb.ap ident.left) r).both
      (rowPC r (kon i) ident.right (samplePC (hz.ap ident.left) e)))))

private theorem coversPC {v w : Fn M} (hv : Computes (bit f) v) (hw : Computes (bit f) w) :
    Check (bit f) (fun j => Covers (v j) (w j)) := by
  unfold Covers
  apply checkEvery _ hw.left
  have e := ((ident (o:=bit f)).right.add ident.right).succ
  exact (Check.lt e (hv.ap ident.left).left).both
    (Check.eq (samplePC (hv.ap ident.left) e) ((hw.ap ident.left).look ident.right).bool)

private theorem validPC (f : Real M) (i a : N M) :
    Check (bit f) (fun j => Valid f i a (lo j) (lo (hi j)) (hi (hi j))) := by
  have v := (ident (o:=bit f)).right.left
  have c := (ident (o:=bit f)).right.right
  have b := c.left
  have z := c.right.left
  have d := c.right.right.left
  have t := c.right.right.right.left
  have q := c.right.right.right.right.left
  have k := c.right.right.right.right.right.left
  have w := c.right.right.right.right.right.right
  exact (innerPC v b d).both ((outerPC i v b z d t q).both ((coversPC v w).both
    ((table_check z t).both (rowPC t (kon a) (ident.left.pair k) ((kon 1).pair w)))))

private def stream (f : Real M) (i a j : N M) :=
  if Valid f i a (lo j) (lo (hi j)) (hi (hi j)) then cp 1 (lo (hi j)) else 0

private theorem streamPC (f : Real M) (i a : N M) : Computes (bit f) (stream f i a) := by
  apply ((validPC f i a).choose ((kon 1).pair ident.right.left) (kon 0)).cong
  intro t
  by_cases d : Valid f i a (lo t) (lo (hi t)) (hi (hi t)) <;>
    simp only [stream,d,ite_false]

private theorem marks (h : Enumerates (stream f i a) W) (n v : N M) :
    Mark W n v ↔ ∃ c, Valid f i a n v c := by
  rw [h]
  simp only [stream,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,ht⟩
    split at ht
    · rename_i q
      rw [← (cp_inj ht).2]
      exact ⟨_,q⟩
    exact (tagged_ne _ ht).elim
  rintro ⟨c,hc⟩
  exact ⟨cp v c,by simp only [lo_cp,hi_cp,ite_eq_left hc]⟩

/-- Input is the single packed tape `(R ⊕ s) ⊕ u`. -/
def nested (f : Real M) (i a n : N M) (x : Real M) :=
  ∃ v c, Valid f i a n v c ∧ InCyl x v

/-- One actual program in the base oracle enumerates the cylinders for all levels. -/
theorem nested_test (f : Real M) (i a : N M) :
    ∃ p W, Computes (bit f) p ∧ Enumerates p W ∧
      ∀ n x, OpenAt W n x ↔ nested f i a n x := by
  obtain ⟨W,h⟩ := represents (streamPC f i a).1
  refine ⟨_,W,streamPC f i a,h,fun n x => ⟨?_,?_⟩⟩
  · rintro ⟨v,hv,k⟩
    obtain ⟨c,hc⟩ := (marks h n v).mp hv
    exact ⟨v,c,hc,k⟩
  rintro ⟨v,c,hc,k⟩
  exact ⟨v,(marks h n v).mpr ⟨c,hc⟩,k⟩

private theorem ev_spec (x y : Real M) (j : N M) :
    bit (join x y) (ev j) = bit x j ∧ bit (join x y) (S (ev j)) = bit y j := join_spec x y j

private theorem inner_sound (h : Inner f v b d) (l : InCyl (join (join R s) u) v) :
    Agree (sample b) (join f R) d := by
  intro j hj
  rcases parity j with ⟨k,rfl|rfl⟩
  · rw [(ev_spec f R k).1]
    exact (h k (llt (leP _ _) hj)).2.1
  obtain ⟨lt,_,hk⟩ := h k (llt (ll (leP _ _) (.inr (next _))) hj)
  rw [hk,(sample_mem v).same l _ lt,(ev_spec (join R s) u (ev k)).1,
    (ev_spec R s k).1,(ev_spec f R k).2]

private theorem outer_sound (h : Outer i v b z d t q) (l : InCyl (join (join R s) u) v)
    (g : Agree (sample b) (join f R) d) (e : Implements (join f R) i (bit y)) :
    Agree (sample z) (join y s) (lo t) := by
  intro j hj
  rcases parity j with ⟨k,rfl|rfl⟩
  · obtain ⟨_,_,lt,vb,r⟩ := h k (llt (leP _ _) hj)
    rw [(ev_spec y s k).1]
    exact (e.read ((verified_local (g.mono lt)).mp vb) r).symm
  obtain ⟨lt,hk,_⟩ := h k (llt (ll (leP _ _) (.inr (next _))) hj)
  rw [hk,(sample_mem v).same l _ lt,(ev_spec (join R s) u (S (ev k))).1,
    (ev_spec R s k).2,(ev_spec y s k).2]

private theorem covers_sound (h : Covers v w) (l : InCyl (join (join R s) u) v) : InCyl u w := by
  intro j hj
  obtain ⟨lt,hk⟩ := h j hj
  rwa [(sample_mem v).same l _ lt,(ev_spec (join R s) u j).2] at hk

private theorem transcripts (e : Implements (join f R) i (bit y)) (n : N M) :
    ∃ q d, ∀ j, j < n → lo (look q j) ≤ d ∧ Verified (join f R) (look q j) ∧
      Row (look q j) i j (bit y j) := by
  let P := fun j t => Verified (join f R) t ∧ Row t i j (bit y j)
  have dec : Check (bit (join (join f R) y)) (fun k => P (lo k) (hi k)) :=
    (show Check (bit (join (join f R) y)) (fun k => Verified (join f R) (hi k)) from
      Computes.trans (join_l _ _) (verifiedPC _ ident.right)).both
    (rowPC ident.right (kon i) ident.left (Computes.ap (join_r _ _) ident.left))
  obtain ⟨r,hr,good⟩ := RR.Internal.choose_check (P:=P) dec e.gives
  obtain ⟨d,l⟩ := finite_bound hr.1 n
  refine ⟨tab n r,d,fun j hj => ?_⟩
  rw [look_tab hr.1 hj]
  exact ⟨ll (RR.Internal.lo_le _) (l j hj),good j⟩

private theorem even_lt {j m : N M} (h : j < m) : ev j < ev m :=
  IU823FO.trans (next _) (evlt h)

/-- The two selected programs compute the requested oracle and enumerate
its test. No computability of the selection of those programs is used. -/
theorem nested_exact {p : Fn M} (e : Implements (join f R) i (bit y))
    (g : Implements (join y s) a p) (hp : Enumerates p W) (n : N M) :
    nested f i a n (join (join R s) u) ↔ OpenAt W n u := by
  constructor
  · rintro ⟨v,c,hc,hv⟩
    obtain ⟨hb,hz,hw,ok,row⟩ := hc
    have l := outer_sound hz hv (inner_sound hb hv) e
    have out := g.read ((verified_local l).mp ok) row
    exact ⟨_,(hp n _).mpr ⟨_,out⟩,covers_sound hw hv⟩
  rintro ⟨w,hw,hu⟩
  obtain ⟨k,hk⟩ := (hp n w).mp hw
  obtain ⟨t,ok,row⟩ := (g _ _).mpr hk
  obtain ⟨q,d,hq⟩ := transcripts e (lo t)
  let m := plus d (plus (lo t) (lo w))
  let v := Cyl (join (join R s) u) (ev (ev m))
  let b := Cyl (join f R) (ev d)
  let z := Cyl (join y s) (ev (lo t))
  have lv : lo v = ev (ev m) := lo_tab _ _
  have av := agreeCyl (sample_mem v)
  have ab := agreeCyl (sample_mem b)
  have az := agreeCyl (sample_mem z)
  refine ⟨v,cp b (cp z (cp d (cp t (cp q (cp k w))))),?_,own _ _⟩
  simp only [Valid,lo_cp,hi_cp]
  refine ⟨?_,?_,?_,(verified_local (az.mono (leP _ _))).mp ok,row⟩
  · intro j hj
    have l : j < m := tll hj (leP _ _)
    have a := even_lt (even_lt l)
    rw [lv,← ab _ (even_lt hj),← ab _ (evlt hj),← av _ a,
      (ev_spec (join R s) u (ev j)).1,(ev_spec R s j).1,
      (ev_spec f R j).1,(ev_spec f R j).2]
    exact ⟨a,rfl,rfl⟩
  · intro j hj
    have l : j < m := tll hj (ll (leP _ _) (leQ _ _))
    have a := even_lt (evlt l)
    obtain ⟨lt,vb,r⟩ := hq j hj
    rw [lv,← az _ (even_lt hj),← az _ (evlt hj),← av _ a,
      (ev_spec (join R s) u (S (ev j))).1,(ev_spec R s j).2,
      (ev_spec y s j).1,(ev_spec y s j).2]
    exact ⟨a,rfl,lt,(verified_local (ab.mono (ll lt (leP _ _)))).mp vb,r⟩
  intro j hj
  have l : j < m := tll hj (ll (leQ _ _) (leQ _ _))
  have a : S (ev j) < ev (ev m) := tll (evlt l) (leP _ _)
  rw [lv,← av _ a,(ev_spec (join R s) u j).2]
  exact ⟨a,hu j hj⟩

end FirstJump.SimulationInternal
