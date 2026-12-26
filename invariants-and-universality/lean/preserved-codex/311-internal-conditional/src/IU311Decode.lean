import IU311Fill
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

theorem bounded_nat (n : N M) : M.sub n.v M.omega := by
  apply D.ind (r:=fun i => M.sub i.v M.omega) _ (empty_sub _) _ n
  · obj311
  intro i ih x hx
  exact ((mem_succ _ _).mp hx).elim (ih x) (fun e => e.symm ▸ i.ok)

theorem small_nat (n : N M) : Small M n.v := by
  obtain ⟨g,hg,he⟩ := map_exists n.v (V.root _)
  exact ⟨n,g,hg,fun i j hi hj e => by rwa [he i hi,he j hj] at e,
    fun i hi => by rwa [he _ hi]⟩

def indexAt (w i : N M) := lo (pop (hi w) i)
def decode (M : Model.{u}) (p : M.obj) (w : N M) :=
  cut M (Cantor M) fun r => ∃ i : N M, i < lo w ∧ read M p (indexAt w i).v = r

variable {Γ : Type u} {A : Ctx M Γ} {p : Γ → M.obj} {w i : Γ → N M}

theorem numIndex (hw : Num A w) (hi : Num A i) :
    Num A (fun t => indexAt (w t) (i t)) := by unfold indexAt pop; fx

theorem vDecode (hp : V A p) (hw : Num A w) :
    V A (fun t => decode M (p t) (w t)) := by
  unfold decode
  repeat' first | with_reducible apply numIndex | step311

theorem decode_iff (p : M.obj) (w : N M) (r : M.obj) :
    M.mem r (decode M p w) ↔ M.mem r (Cantor M) ∧
      ∃ i : N M, i < lo w ∧ read M p (indexAt w i).v = r :=
  mem_cut _ (by repeat' first | with_reducible apply numIndex | step311) _

theorem decode_fin (p : M.obj) (w : N M) : Win M (decode M p w) := by
  let f (x : M.obj) := read M p (indexAt w (asN M x)).v
  have hf : V (base M) f := by unfold f; repeat' first | with_reducible apply numIndex | step311
  obtain ⟨s,hs⟩ := IU823FO.replace (lo w).v hf
  have sm := (small_nat (lo w)).image hf (b:=s) (by
    intro y
    rw [hs]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm)
  refine ⟨sm.subset ?_,fun r hr => ((decode_iff _ _ _).mp hr).1⟩
  intro r hr
  obtain ⟨_,i,hi,rfl⟩ := (decode_iff _ _ _).mp hr
  exact (hs _).mpr ⟨i.v,hi,by unfold f; rw [asN_v]⟩

theorem decode_sub (p : M.obj) (w : N M) : M.sub (decode M p w) (rangeOf M p) := by
  intro r hr
  obtain ⟨hc,i,_,e⟩ := (decode_iff _ _ _).mp hr
  exact (ranges_spec _ _ _).mpr ⟨hc,_,e⟩

def prepend (j w : N M) := cp (S (lo w)) (cp j (hi w))

theorem decode_add (p : M.obj) (w j : N M) (h : M.mem (read M p j.v) (Cantor M)) :
    decode M p (prepend j w) = adjoin M (decode M p w) (read M p j.v) := by
  have a : lo (prepend j w) = S (lo w) := lo_cp _ _
  have z : indexAt (prepend j w) 0 = j := by
    rw [indexAt,prepend,hi_cp,pop,iter_zero _ (s:=fun _ x => hi x) (fun _ k => k.hi),lo_cp]
  have s (i : N M) : indexAt (prepend j w) (S i) = indexAt w i := by
    rw [indexAt,prepend,hi_cp,pop_shift,hi_cp]
    rfl
  apply M.ext
  intro r
  rw [adjoin_iff,decode_iff,decode_iff,a]
  constructor
  · rintro ⟨hr,i,hi,rfl⟩
    rcases casesN i with rfl|⟨l,rfl⟩
    · exact .inr (by rw [z])
    · exact .inl ⟨hr,l,ss.mp hi,by rw [s]⟩
  · rintro (⟨hr,i,hi,rfl⟩|rfl)
    · exact ⟨hr,S i,ss.mpr hi,by rw [s]⟩
    · exact ⟨h,0,ltS.mpr (by
        rcases split_lt (lo w) 0 with e|e
        · exact (lt0 _ e).elim
        · exact e),by rw [z]⟩

theorem decode_all {d : M.obj} (p : M.obj) (hd : Small M d) (hs : M.sub d (rangeOf M p)) :
    ∃ w, decode M p w = d := by
  apply hd.induct (P:=fun t => ∃ w, decode M p w = t)
  · repeat' first | with_reducible apply vDecode | step311
  · refine ⟨cp 0 0,M.ext _ _ fun x => ?_⟩
    rw [decode_iff,lo_cp]
    exact ⟨fun ⟨_,i,hi,_⟩ => (lt0 i hi).elim,fun h => (M.empty_spec _ h).elim⟩
  rintro t _ ⟨w,rfl⟩ x hx _
  obtain ⟨hc,j,rfl⟩ := (ranges_spec _ _ _).mp (hs _ hx)
  exact ⟨_,decode_add _ w j hc⟩


def output (M : Model.{u}) (g p : M.obj) (i : N M) :=
  point M g (decode M p (lo i)) (lo (hi i)) (hi (hi i))
def stream (M : Model.{u}) (g p : M.obj) := tab M M.omega (fun i => output M g p (asN M i))
def lift (M : Model.{u}) (g : M.obj) := tab M (Pads M) (stream M g)

theorem vOutput {g : Γ → M.obj} (hg : V A g) (hp : V A p) (hi : Num A i) :
    V A (fun t => output M (g t) (p t) (i t)) := by
  unfold output point token
  repeat' first | with_reducible apply vDecode | step311

theorem vStream {g : Γ → M.obj} (hg : V A g) (hp : V A p) :
    V A (fun t => stream M (g t) (p t)) :=
  vTab (V.const _) (vOutput hg.up hp.up (Num.norm (V.last _)))

theorem stream_spec (g p : M.obj) :
    On M M.omega (stream M g p) ∧
      ∀ i : N M, read M (stream M g p) i.v = output M g p i := by
  have h := tab_spec M.omega (f:=fun i => output M g p (asN M i))
    (vOutput (V.const _) (V.const _) (Num.norm (V.root _)))
  exact ⟨h.1,fun i => by rw [stream,h.2 _ i.ok,asN_v]⟩

variable {g : M.obj}

theorem stream_range (hg : Bank M g) (p : M.obj) :
    Pad M (stream M g p) ∧ Ranges M (stream M g p) (batch M g (rangeOf M p)) := by
  refine ⟨⟨(stream_spec _ _).1,fun i hi => ?_⟩,fun r => ?_⟩
  · rw [letter_iff,(stream_spec _ _).2 ⟨i,hi⟩]
    exact .inl (hg.real _ (decode_fin _ _) _ _)
  rw [batch_spec hg]
  constructor
  · rintro ⟨d,hd,hs,k,j,rfl⟩
    obtain ⟨w,rfl⟩ := decode_all p hd.1 hs
    exact ⟨hg.real _ hd k j,cp w (cp k j),by
      simp only [(stream_spec _ _).2,output,lo_cp,hi_cp]⟩
  · rintro ⟨_,i,rfl⟩
    rw [(stream_spec _ _).2]
    exact ⟨_,decode_fin _ _,decode_sub _ _,_,_,rfl⟩

theorem build_X (hg : Bank M g) {s : M.obj} (hs : Xh M s) :
    X M (read M (build M g) s) := by
  refine ⟨?_,build_infinite hg hs⟩
  rw [(build_spec _).2 _ hs]
  obtain ⟨p,_,h⟩ := hs
  have e : s = rangeOf M p := M.ext _ _ fun r => (h r).trans (ranges_spec _ _ _).symm
  rw [e]
  exact ⟨_,stream_range hg p⟩

theorem lift_spec (hg : Bank M g) :
    On M (Pads M) (lift M g) ∧
      ∀ p, Pad M p → Pad M (read M (lift M g) p) ∧
        Ranges M (read M (lift M g) p) (read M (build M g) (rangeOf M p)) := by
  have h := tab_spec (Pads M) (f:=stream M g) (vStream (V.const _) (V.root _))
  refine ⟨h.1,fun p hp => ?_⟩
  rw [lift,h.2 _ ((mem_pads _ _).mpr hp),
    (build_spec _).2 _ ⟨p,hp,ranges_spec _ _⟩]
  exact stream_range hg p

end IU311Internal
