import IU221Screens
import IU222Inner

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU225.CylinderDensity
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4900

def Alive (W : Real M) (n : N M) (x : Real M) := ¬stage W 0 n x
def Prefix (n w : N M) (x : Real M) := Cyl x n = w
def Survivor (W : Real M) (n w : N M) := slice (Alive W n) n w
def ClosedCell (W : Real M) (n m w : N M) (x : Real M) := Prefix n w x ∧ Alive W m x
def TailCell (W : Real M) (n m w : N M) (x : Real M) := Prefix n w x ∧ Tail W 0 n m x

def Majority (W : Real M) (n m w : N M) :=
  pow m < stretch (size (ClosedCell W n m w) m) (S n)
def Bad (W : Real M) (n m w : N M) :=
  stretch (size (ClosedCell W n m w) m) (S n) ≤ pow m

variable {W : Real M} {n m l w : N M}
variable {Γ : Type u} {A : Ctx M Γ}
variable {a d e : Γ → N M} {x : Γ → Real M}

theorem aliveD (h : Num A d) (r : RV A x) :
    D A (fun z => Alive W (d z) (x z)) :=
  (stageD (RV.const W) (Num.const 0) h r).neg

theorem prefixD (r : RV A x) (h : Num A a) : D A (fun z => Prefix n (a z) (x z)) :=
  (cylD r (Num.const n)).eq h

theorem aliveR (W : Real M) (m : N M) : Region M (Alive W m) :=
  fun r => aliveD (Num.const m) r
theorem prefixR (n w : N M) : Region M (Prefix n w) :=
  fun r => prefixD r (Num.const w)
theorem closedR (W : Real M) (n m w : N M) : Region M (ClosedCell W n m w) :=
  fun r => (prefixR n w r).and (aliveR W m r)
theorem tailCellR (W : Real M) (n m w : N M) : Region M (TailCell W n m w) :=
  fun r => (prefixR n w r).and (tailR W 0 n m r)
theorem prefixL (n w : N M) : Local n (Prefix n w) :=
  fun _ _ h e => (cyl_eq h).symm.trans e
theorem aliveL (W : Real M) (m : N M) : Local m (Alive W m) :=
  (stageL W 0 m).neg
theorem closedL (h : n ≤ m) : Local m (ClosedCell W n m w) :=
  fun x y q e => ⟨(prefixL n w).upward h x y q e.1,aliveL W m x y q e.2⟩

theorem surviving_prefix (h : Survivor W n w) {x : Real M} (p : Prefix n w x) :
    Alive W n x := by
  apply from_slice (aliveL W n)
  change Cyl x n = w at p
  rwa [p]

theorem survivorD (h : Num A a) : D A (fun t => Survivor W n (a t)) :=
  sliceD (aliveR W n) (Num.const n) h

theorem closed_sizeD (ha : Num A a) (hd : Num A d) :
    Num A (fun t => size (ClosedCell W n (d t) (a t)) (d t)) := by
  unfold size
  apply countD
  change D A.up (fun z => slice (ClosedCell W n (d z.1) (a z.1)) (d z.1) (asN M z.2))
  apply D.exR
  let y := RV.view (V.last A.up)
  exact ((Num.norm (V.last A)).up.eq (cylD y hd.up.up)).and
    ((prefixD y ha.up.up).and (aliveD hd.up.up y))

theorem badD (ha : Num A a) (hd : Num A d) :
    D A (fun t => Bad W n (d t) (a t)) :=
  (stretchD (closed_sizeD ha hd) (Num.const (S n))).le (stretchD (Num.const 1) hd)

theorem bad_later (nm : n ≤ m) (ml : m ≤ l) (b : Bad W n m w) : Bad W n l w := by
  apply (total _ _).resolve_right
  intro good
  have before := preserve_lower (closedR W n m w) (closedR W n l w)
    (closedL nm) ml (fun x h => ⟨h.1,fun z => h.2 (stage_mono ml x z)⟩) good
  exact nlt b before

/-- Internal finite maximum of all witnessed failures. The root cylinders
are bounded by an internal numeral, even when n is nonstandard. -/
theorem one_bad_stage (h : ∀ w, Survivor W n w → ∃ m, n ≤ m ∧ Bad W n m w) :
    ∃ m, n ≤ m ∧ ∀ w, Survivor W n w → Bad W n m w := by
  obtain ⟨k,kb⟩ := (level_count n).bounded
  suffices ∃ m, n ≤ m ∧ ∀ w, w < k → Survivor W n w → Bad W n m w by
    obtain ⟨m,nm,last⟩ := this
    exact ⟨m,nm,fun w s => last w (kb w (hitLevel s)) s⟩
  apply D.ind (r := fun k => ∃ m, n ≤ m ∧ ∀ w, w < k → Survivor W n w → Bad W n m w)
    _ _ _ k
  · repeat' first | with_reducible apply badD | with_reducible apply survivorD | fo4
  · exact ⟨n,IU823FO.refl _,fun w h => (lt0 _ h).elim⟩
  · intro v ⟨m,nm,e⟩
    by_cases s : Survivor W n v
    · obtain ⟨l,nl,f⟩ := h v s
      rcases total m l with ml|lm
      · refine ⟨l,nl,fun u hu r => ?_⟩
        rcases ltS.mp hu with rfl|hu
        · exact f
        · exact bad_later nm ml (e u hu r)
      · refine ⟨m,nm,fun u hu r => ?_⟩
        rcases ltS.mp hu with rfl|hu
        · exact bad_later nl (Or.inr lm) f
        · exact e u hu r
    · exact ⟨m,nm,fun u hu r => (ltS.mp hu).elim (fun q => (s (q ▸ r)).elim)
        (fun u' => e _ u' r)⟩

theorem pow_scale (n d : N M) : stretch (pow n) d = pow (plus n d) := by
  unfold pow; rw [← stretch_assoc]

theorem twice_size (a : N M) : stretch a 1 = plus a a := by
  simp only [show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero]

theorem prefix_size (h : Survivor W n w) (d : N M) :
    size (Prefix n w) (plus n d) = pow d := by
  have atn : size (Prefix n w) n = 1 := by
    apply Card.value
    apply Card.one (a := w)
    intro v
    constructor
    · rintro ⟨x,rfl,e⟩; exact e
    · rintro rfl
      obtain ⟨x,p,_⟩ := h
      exact ⟨x,p,p.symm⟩
  rw [size_scale (prefixR n w) (prefixL n w),atn]
  rfl

/-- In one failed fibre at depth m there are at least half a cylinder's
worth of delayed exclusions, without using subtraction of measures. -/
theorem bad_loses_half {d : N M} (s : Survivor W n w)
    (h : Bad W n (plus n d) w) :
    pow d ≤ stretch (size (TailCell W n (plus n d) w) (plus n d)) 1 := by
  let m := plus n d
  let p := size (ClosedCell W n m w) m
  let q := size (TailCell W n m w) m
  have nm : n ≤ m := leP _ _
  have partition : pow d = plus p q := by
    rw [← prefix_size s d]
    apply size_add (T := Prefix n w) (closedR W n m w) (tailCellR W n m w)
      (closedL nm) (fun _ a b => a.2 b.2.1)
    intro x
    refine ⟨fun z => ?_,fun e => e.elim And.left And.left⟩
    by_cases cut : stage W 0 m x
    · exact .inr ⟨z,cut,surviving_prefix s z⟩
    · exact .inl ⟨z,cut⟩
  have plus_one : plus (1 : N M) n = S n := by
    rw [comm 1 n,show (1 : N M) = S 0 from rfl,ps,p0]
  have comp : stretch (stretch p 1) n ≤ stretch (pow d) n := by
    rw [← stretch_assoc,plus_one,pow_scale,comm d n]
    exact h
  have half : plus p p ≤ pow d := by simpa only [twice_size] using cancel_stretch comp
  rw [partition] at half
  have pq : p ≤ q := drop_add half
  rw [partition,twice_size]
  exact monoL _ pq

theorem tail_fibre_seq (W : Real M) (n m : N M) :
    SeqDef M (fun w => slice (TailCell W n m w) m) := by
  intro Γ A w v hw hv
  apply D.exR
  let x := RV.view (V.last A)
  exact (hv.up.eq (cylD x (Num.const m))).and
    ((prefixD x hw.up).and (tailR W 0 n m x))

theorem tail_fibre_word (nm : n ≤ m) {u : N M}
    (h : slice (TailCell W n m w) m u) :
    slice (Tail W 0 n m) m u ∧ Cyl (unword u) n = w := by
  obtain ⟨x,rfl,p,f⟩ := h
  exact ⟨⟨x,rfl,f⟩,(cyl_eq ((agreeCyl (unword_cyl (Cyl x m))).mono nm)).symm.trans p⟩

/-- At a common bad refinement, inject all root-cylinder copies into
two copies of the excess-open tail. Each target word determines its
own root prefix, so the different fibre injections never collide. -/
theorem count_bad (ad : AD M) {d : N M}
    (h : ∀ w, Survivor W n w → Bad W n (plus n d) w) :
    stretch (size (Alive W n) n) d ≤ stretch (size (Tail W 0 n (plus n d)) (plus n d)) 1 := by
  let m := plus n d
  let B := Survivor W n
  let F := fun w => slice (TailCell W n m w) m
  let Q := slice (Tail W 0 n m) m
  have nm : n ≤ m := leP _ _
  have bD : LocalPred M B := slice_local (aliveR W n) n
  have fD : SeqDef M F := tail_fibre_seq W n m
  have dD : LocalPred M (Level d) := fun a => levelD (Num.const d) a
  have fLocal (a : N M) : LocalPred M (F a) := slice_local (tailCellR W n m a) m
  have fCard (a : N M) : Card (F a) (size (TailCell W n m a) m) :=
    size_card (tailCellR W n m a) m
  have enough (w : N M) (hw : B w) : Embeds (Level d) (Copies (F w) 1) :=
    (embeds_iff (level_count d) (copy_count (fLocal w) (fCard w) 1)).mpr
      (bad_loses_half hw (h w hw))
  obtain ⟨g,hg⟩ := uniform ad bD (P := fun _ => Level d)
    (fun _ i => dD i) (fibresD fD 1) enough
  let f := fun t : N M => IU821FO.row M g (lo t) (hi t)
  have fIn : Inside f := by
    apply graph_exists
    let u := Num.norm (V.root M)
    exact (rowD (V.const g) u.lo).call u.hi
  apply (copy_count bD (size_card (aliveR W n) n) d).le
    (copy_count (slice_local (tailR W 0 n m) m) (size_card (tailR W 0 n m) m) 1) fIn
  · rintro _ ⟨w,a,rfl,hw,ha⟩
    obtain ⟨u,v,e,fu,fv⟩ := (hg w hw).1 a ha
    refine ⟨u,v,?_ ,(tail_fibre_word nm fu).1,fv⟩
    simpa only [f,lo_cp,hi_cp] using e
  · rintro _ _ ⟨w,a,rfl,hw,ha⟩ ⟨v,b,rfl,hv,hb⟩ eq
    have e : IU821FO.row M g w a = IU821FO.row M g v b := by
      simpa only [f,lo_cp,hi_cp] using eq
    have p := tail_fibre_word nm (unpack ((hg w hw).1 a ha)).2.1
    have q := tail_fibre_word nm (unpack ((hg v hv).1 b hb)).2.1
    have uv := p.2.symm.trans
      ((congrArg (fun x => Cyl (unword (lo x)) n) e).trans q.2)
    subst v
    rw [(hg w hw).2 _ _ ha hb e]

/-- Actual fixed-cylinder majority of every later dyadic closed
approximation, not just a global excess-tail estimate. -/
theorem fixed_majority_closed (ad : AD M) {b : N M} (big : Large W b) :
    ∃ n w, Survivor W n w ∧ ∀ m, n ≤ m → Majority W n m w := by
  obtain ⟨n,near⟩ := near_stage W 0 (S b)
  apply Classical.byContradiction
  intro none
  have failure (w : N M) (s : Survivor W n w) : ∃ m, n ≤ m ∧ Bad W n m w := by
    apply Classical.byContradiction
    intro no
    exact none ⟨n,w,s,fun m nm =>
      (total _ _).resolve_left (fun h => no ⟨m,nm,h⟩)⟩
  obtain ⟨m,nm,last⟩ := one_bad_stage failure
  obtain ⟨d,rfl⟩ := apart nm
  have injection := count_bad ad last
  have comparison := stretch_mono b injection
  have localCount := stretch_lt d (closed_gt big n)
  have plus_one : plus (1 : N M) b = S b := by
    rw [comm 1 b,show (1 : N M) = S 0 from rfl,ps,p0]
  rw [← stretch_assoc,← stretch_assoc,comm d b,plus_one] at comparison
  rw [pow_scale,← stretch_assoc] at localCount
  exact nlt (ll comparison (near_tail near nm)) localCount

theorem nonnull_has_majority {P : Real M → Prop} (ad : AD M) (p : Region M P)
    (h : ¬ IU222FO.Dyadic.Vanishes P) :
    ∃ (W : Real M) (b n w : N M),
      Large W b ∧ (∀ x, ¬OpenAt W 0 x → P x) ∧ Survivor W n w ∧
        ∀ m, n ≤ m → Majority W n m w := by
  obtain ⟨W,b,hb,sub⟩ := IU222FO.Dyadic.inner ad p h
  obtain ⟨n,w,s,maj⟩ := fixed_majority_closed ad hb
  exact ⟨W,b,n,w,hb,sub,s,maj⟩

end IU225.CylinderDensity
