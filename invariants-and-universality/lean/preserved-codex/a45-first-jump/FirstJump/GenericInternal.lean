import RR.ModelTickets

/-! The prescribed generic and the partial diagonal in an arbitrary model.
Every program, word, use bound and coincidence index is a model natural. -/

open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.GenericInternal
universe u
variable {M : Model.{u}}
open Classical Computes IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500
variable {x y g r W : Real M} {i j k e n w : N M}

private theorem high_le (t : N M) : hi t ≤ t := by
  have a := (pick_iff (0 : N M) (fun b => ∃ a, cp a b = t) (hi t)).mp rfl
  rcases a with ⟨⟨a,l⟩,_⟩|⟨p,_⟩
  · exact ll (cpR a _) (.inl l)
  rw [p]; exact zle _

private theorem high_lt (h : lo e ≠ 0) : hi e < e := by
  have u := (pick_iff (0 : N M) (fun a => ∃ b, cp a b = e) (lo e)).mp rfl
  obtain ⟨b,hb⟩ := (u.resolve_right (fun p => h p.1)).1
  obtain ⟨z,hz⟩ := (casesN (lo e)).resolve_left h
  rw [hz] at hb
  rw [← hb,hi_cp]
  apply tll _ (ll (leT _) (leP _ _))
  rw [sp]
  exact ltS.mpr (leQ _ _)

private def Conflict (x : Real M) (e i : N M) :=
  ∃ a b, Out x e i a ∧ Out x e i b ∧ a ≠ b

private theorem conflictDef {Γ : Type u} {A : Ctx M Γ} {d q : Γ → N M} (x : Real M)
    (u : Num A d) (v : Num A q) : D A (fun z => Conflict x (d z) (q z)) := by
  apply D.exN
  apply D.exN
  let a := (Num.norm (V.last A)).up
  let b := Num.norm (V.last A.up)
  exact (outD x u.up.up v.up.up a).and ((outD x u.up.up v.up.up b).and (a.eq b).neg)

private theorem deterministic_step {t s a b : N M} (p : Verified x t) (q : Verified x s)
    (u : Row t e i a) (v : Row s e i b)
    (low : ∀ c, c < e → ∀ l, ¬Conflict x c l)
    (recurs : ∀ l, hi l < hi i → ¬Conflict x e l) : a = b := by
  have same {c l d f : N M} (h : c < e) (m : Row t c l d) (r : Row s c l f) : d = f :=
    Classical.byContradiction fun neq => low c h l ⟨d,f,⟨_,p,m⟩,⟨_,q,r⟩,neq⟩
  have m := p _ _ _ u
  have r := q _ _ _ v
  unfold Rule at m r
  dsimp only at m r
  by_cases h : lo e = 0
  · rw [ite_eq_left h] at m r
    exact m.trans r.symm
  rw [ite_eq_right h] at m r
  have la : lo (hi e) < e := llt (RR.Internal.lo_le _) (high_lt h)
  have lb : lo (hi (hi e)) < e := llt (ll (RR.Internal.lo_le _) (high_le _)) (high_lt h)
  have lc : hi (hi (hi e)) < e := llt (ll (high_le _) (high_le _)) (high_lt h)
  by_cases h1 : pred (lo e) = 0
  · rw [ite_eq_left h1] at m r
    exact m.trans r.symm
  rw [ite_eq_right h1] at m r
  by_cases h2 : pred (pred (lo e)) = 0
  · rw [ite_eq_left h2] at m r
    exact m.trans r.symm
  rw [ite_eq_right h2] at m r
  by_cases h3 : pred (pred (pred (lo e))) = 0
  · rw [ite_eq_left h3] at m r
    obtain ⟨c,hc,rfl⟩ := m
    obtain ⟨d,hd,rfl⟩ := r
    rw [same la hc hd]
  rw [ite_eq_right h3] at m r
  by_cases h4 : pred (pred (pred (pred (lo e)))) = 0
  · rw [ite_eq_left h4] at m r
    obtain ⟨c,hc,rfl⟩ := m
    obtain ⟨d,hd,rfl⟩ := r
    rw [same la hc hd]
  rw [ite_eq_right h4] at m r
  by_cases h5 : pred (pred (pred (pred (pred (lo e))))) = 0
  · rw [ite_eq_left h5] at m r
    obtain ⟨c,hc,rfl⟩ := m
    obtain ⟨d,hd,rfl⟩ := r
    rw [same la hc hd]
  rw [ite_eq_right h5] at m r
  by_cases h6 : pred (pred (pred (pred (pred (pred (lo e)))))) = 0
  · rw [ite_eq_left h6] at m r
    obtain ⟨c,hc,vc⟩ := m
    obtain ⟨d,hd,vd⟩ := r
    obtain rfl := same lb hc hd
    exact same la vc vd
  rw [ite_eq_right h6] at m r
  by_cases h7 : pred (pred (pred (pred (pred (pred (pred (lo e))))))) = 0
  · rw [ite_eq_left h7] at m r
    obtain ⟨c,hc,u,hu,rfl⟩ := m
    obtain ⟨d,hd,v,hv,rfl⟩ := r
    rw [same la hc hd,same lb hu hv]
  rw [ite_eq_right h7] at m r
  by_cases h8 : pred (pred (pred (pred (pred (pred (pred (pred (lo e)))))))) = 0
  · rw [ite_eq_left h8] at m r
    by_cases hz : hi i = 0
    · rw [ite_eq_left hz] at m r
      exact same la m r
    rw [ite_eq_right hz] at m r
    obtain ⟨c,hc,vc⟩ := m
    obtain ⟨d,hd,vd⟩ := r
    have l : hi (cp (lo i) (pred (hi i))) < hi i := by
      obtain ⟨j,hj⟩ := (casesN (hi i)).resolve_left hz
      rw [hi_cp,hj,pred_s]
      exact next _
    have eq : c = d := Classical.byContradiction fun neq =>
      recurs _ l ⟨c,d,⟨_,p,hc⟩,⟨_,q,hd⟩,neq⟩
    rw [eq] at vc
    exact same lb vc vd
  rw [ite_eq_right h8] at m r
  by_cases h9 : pred (pred (pred (pred (pred (pred (pred (pred (pred (lo e))))))))) = 0
  · rw [ite_eq_left h9] at m r
    apply anti
    · apply (total _ _).resolve_right
      intro l
      obtain ⟨z,hz,nz'⟩ := m.2 _ l
      exact nz' (same la hz r.1)
    apply (total _ _).resolve_right
    intro l
    obtain ⟨z,hz,nz'⟩ := r.2 _ l
    exact nz' (same la m.1 hz).symm
  rw [ite_eq_right h9] at m r
  obtain ⟨c,hc,vc⟩ := m
  obtain ⟨d,hd,vd⟩ := r
  obtain rfl := same la hc hd
  by_cases hz : c = 0
  · rw [ite_eq_left hz] at vc vd
    exact same lb vc vd
  rw [ite_eq_right hz] at vc vd
  exact same lc vc vd

/-- All internal verified output transcripts for a program and input agree.
The two minima are taken inside the model, including in nonstandard models. -/
theorem out_unique {a b : N M} (u : Out x e i a) (v : Out x e i b) : a = b := by
  apply Classical.byContradiction
  intro neq
  have h : ∃ e i, Conflict x e i := ⟨e,i,a,b,u,v,neq⟩
  have p : LocalPred M (fun e => ∃ i, Conflict x e i) := by
    intro Γ A d w
    apply D.exN
    exact conflictDef x w.up (Num.norm (V.last A))
  obtain ⟨⟨i,hi'⟩,small⟩ := min_spec p h
  let c := minim (fun e => ∃ i, Conflict x e i)
  have q : LocalPred M (fun n => ∃ i, hi i = n ∧ Conflict x c i) := by
    intro Γ A d w
    apply D.exN
    let z := Num.norm (V.last A)
    exact (z.hi.eq w.up).and (conflictDef x (Num.const c) z)
  obtain ⟨⟨j,rj,a,b,⟨t,ht,ta⟩,⟨s,hs,sb⟩,ab⟩,lt⟩ := min_spec (P:=fun n => ∃ i, hi i = n ∧ Conflict x c i) q ⟨hi i,i,rfl,hi'⟩
  apply ab
  apply deterministic_step ht hs ta sb
  · exact fun d l i h => small d l ⟨i,h⟩
  intro k lk h
  exact lt (hi k) (by rwa [← rj]) ⟨k,rfl,h⟩

/-- The entire binary prefix is defined by the native partial evaluator. -/
def RowMatches (x r : Real M) (e : N M) :=
  ∀ i, i < e → Out x e i (bit r i)

private def CheckedWord (x : Real M) (w a : N M) :=
  Level (lo w) w ∧ ∀ i, i < lo w → Verified x (look a i) ∧
    Row (look a i) (lo w) i (bit (sample w) i)

private theorem wordPC {u v : Fn M} (hu : Computes (bit x) u) (hv : Computes (bit x) v) :
    Check (bit x) (fun i => CheckedWord x (u i) (v i)) := by
  apply Check.both (levelPC hu.left hu)
  apply checkEvery _ hu.left
  have a := (hv.ap ident.left).look ident.right
  exact (verifiedPC x a).both (rowPC a (hu.ap ident.left).left ident.right
    (samplePC (hu.ap ident.left) ident.right))

private theorem word_unique {a b w v : N M} (hw : CheckedWord x w a)
    (hv : CheckedWord x v b) (h : lo w = lo v) : w = v := by
  have same : Agree (sample w) (sample v) (lo w) := by
    intro i hi
    have y := hv.2 i (h ▸ hi)
    rw [← h] at y
    exact out_unique ⟨_,hw.2 i hi⟩ ⟨_,y⟩
  exact ((level_iff _ _).mp hw.1).trans ((cyl_eq same).trans
    (by rw [h]; exact ((level_iff _ _).mp hv.1).symm))

private theorem word_of_match (h : RowMatches x r e) :
    ∃ a, CheckedWord x (Cyl r e) a := by
  let P := fun i t => i < e → Verified x t ∧ Row t e i (bit r i)
  have dec : Check (bit (join x r)) (fun i => P (lo i) (hi i)) :=
    impliesPC (Check.lt ident.left (kon e))
      ((show Check (bit (join x r)) (fun i => Verified x (hi i)) from
        Computes.trans (join_l x r) (verifiedPC x ident.right)).both
      (rowPC ident.right (kon e) ident.left (Computes.ap (join_r x r) ident.left)))
  have live (i : N M) : ∃ t, P i t := by
    by_cases l : i < e
    · obtain ⟨t,q⟩ := h i l
      exact ⟨t,fun _ => q⟩
    exact ⟨0,fun a => (l a).elim⟩
  obtain ⟨f,u,good⟩ := RR.Internal.choose_check (P:=P) dec live
  refine ⟨tab e f,?_,?_⟩
  · rw [Cyl,lo_tab]
    exact ⟨r,rfl⟩
  intro i l
  rw [Cyl,lo_tab] at l
  have v := agreeCyl (sample_mem (Cyl r e)) i l
  rw [look_tab u.1 l,← v,Cyl,lo_tab]
  exact good i l

private def rowStream (x : Real M) (p : N M) :=
  if S (lo p) < lo (lo (hi p)) ∧ CheckedWord x (lo (hi p)) (hi (hi p))
    then cp 1 (lo (hi p)) else 0

private theorem streamPC (x : Real M) : Computes (bit x) (rowStream x) := by
  apply (((Check.lt ident.left.succ ident.right.left.left).both
    (wordPC (x:=x) ident.right.left ident.right.right)).choose
      ((kon 1).pair ident.right.left) (kon 0)).cong
  intro t
  by_cases d : S (lo t) < lo (lo (hi t)) ∧ CheckedWord x (lo (hi t)) (hi (hi t)) <;>
    simp only [rowStream,d,ite_false]

private theorem marks (h : Enumerates (rowStream x) W) (j w : N M) :
    Mark W j w ↔ S j < lo w ∧ ∃ a, CheckedWord x w a := by
  rw [h]
  simp only [rowStream,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,ht⟩
    split at ht
    · rename_i q
      rw [← (cp_inj ht).2]
      exact ⟨q.1,_,q.2⟩
    exact (tagged_ne _ ht).elim
  rintro ⟨l,a,p⟩
  exact ⟨cp w a,by simp only [lo_cp,hi_cp,ite_eq_left (And.intro l p)]⟩

private theorem sparse (h : Enumerates (rowStream x) W) : RR.Internal.Sparse W := by
  refine ⟨fun j w t => ((marks h j w).mp t).1,?_⟩
  intro j w v t u l
  obtain ⟨_,a,ha⟩ := (marks h j w).mp t
  obtain ⟨_,b,hb⟩ := (marks h j v).mp u
  exact word_unique ha hb l

/-- Finiteness means boundedness in the model's own natural numbers. -/
theorem finite_rows (ml : MartinLof x r) : ∃ n, ∀ e, n ≤ e → ¬ RowMatches x r e := by
  obtain ⟨W,h⟩ := represents (streamPC x).1
  obtain ⟨j,t⟩ := ml _ _ (streamPC x) h (sparse h).budget
  refine ⟨S (S j),fun e l f => ?_⟩
  exact t ⟨Cyl r e,(marks h _ _).mpr ⟨by rw [Cyl,lo_tab]; exact Sle.mp l,
    word_of_match f⟩,own _ _⟩

/-- Meeting each dense level enumerated by a total internal oracle program.
Output zero can always be used for silence. -/
def MeetsDense (y g : Real M) :=
  ∀ (p : Fn M) (W : Real M), Computes (bit y) p → Enumerates p W →
    ∀ j, (∀ w, ∃ r, InCyl r w ∧ OpenAt W j r) → OpenAt W j g

variable {C : N M → N M → Prop} {o a b : Fn M}

private def Uniform (x : Real M) (C : N M → N M → Prop) :=
  Check (bit x) (fun p => C (lo p) (hi p))

private theorem Uniform.read (h : Uniform x C) (u : Computes (bit x) a)
    (v : Computes (bit x) b) : Check (bit x) (fun t => C (a t) (b t)) := by
  unfold Uniform at h
  simpa only [lo_cp,hi_cp] using h.pre (u.pair v)

private def Extends (C : N M → N M → Prop) (i w : N M) :=
  ∃ v, lo w ≤ lo v ∧ InCyl (sample v) w ∧ C i v

private def Verdict (C : N M → N M → Prop) (i w : N M) :=
  C i w ∨ ¬ Extends C i w

private theorem check_ext (h : Uniform x C) : Uniform (jump x) (Extends C) := by
  unfold Uniform Extends
  apply jump_query
  exact (Check.le ident.left.right.left ident.right.left).both
    ((inCylPC ident.right ident.left.right).both (h.read ident.left.left ident.right))

private theorem check_verdict (h : Uniform x C) : Uniform (jump x) (Verdict C) := by
  have k : Uniform (jump x) C := Computes.trans (le_jump x) h
  have p := check_ext h
  unfold Uniform at k p
  apply (k.neg.both p).neg.congr
  intro i
  exact ⟨fun u => (Classical.em _).imp_right (fun v w => u ⟨v,w⟩),
    fun u v => u.elim v.1 (fun t => t v.2)⟩

private theorem deciding_hit (h : Uniform x C) (le : TLe x y)
    (gen : MeetsDense (jump y) g) (i : N M) : ∃ w, Verdict C i w ∧ InCyl g w := by
  let p := fun t => if Verdict C i (hi t) then cp 1 (hi t) else 0
  have hp : Computes (bit (jump x)) p :=
    ((check_verdict h).read (kon i) ident.right).choose ((kon 1).pair ident.right) (kon 0)
  obtain ⟨W,u⟩ := represents hp.1
  have t (w : N M) : Mark W 0 w ↔ Verdict C i w := by
    rw [u]
    simp only [p,hi_cp]
    constructor
    · rintro ⟨s,hv⟩
      split at hv
      · rename_i k
        exact (cp_inj hv).2 ▸ k
      exact (tagged_ne _ hv).elim
    exact fun z => ⟨w,ite_eq_left z⟩
  have d (w : N M) : ∃ r, InCyl r w ∧ OpenAt W 0 r := by
    by_cases a : Extends C i w
    · obtain ⟨v,_,l,q⟩ := a
      exact ⟨sample v,l,v,(t v).mpr (Or.inl q),sample_mem v⟩
    exact ⟨sample w,sample_mem w,w,(t w).mpr (Or.inr a),sample_mem w⟩
  obtain ⟨w,l,q⟩ := gen p W (Computes.trans (jump_mono le) hp) u 0 d
  exact ⟨w,(t w).mp l,q⟩

private def Seen (p : Fn M) (j w : N M) :=
  ∃ t, t < lo w ∧
    p (cp j t) = cp 1 (hi (p (cp j t))) ∧ lo (hi (p (cp j t))) ≤ lo w ∧
    InCyl (sample w) (hi (p (cp j t)))

private theorem seenPC {p : Fn M} (hp : Computes (bit x) p) : Uniform x (Seen p) := by
  unfold Uniform Seen
  apply checkSome _ ident.right.left
  have t := hp.ap (ident.left.left.pair ident.right)
  exact (Check.eq t ((kon 1).pair t.right)).both
    ((Check.le t.right.left ident.left.right.left).both
    (inCylPC ident.left.right t.right))

/-- One-genericity over the base, with an actual word witnessing avoidance. -/
theorem one_generic (le : TLe x y) (gen : MeetsDense (jump y) g)
    (p : Fn M) (W : Real M) (hp : Computes (bit x) p) (u : Enumerates p W) (j : N M) :
    OpenAt W j g ∨ ∃ w, InCyl g w ∧ ∀ r, InCyl r w → ¬OpenAt W j r := by
  obtain ⟨w,v,hw⟩ := deciding_hit (seenPC hp) le gen j
  rcases v with ⟨t,_,q,b,a⟩ | l
  · exact Or.inl ⟨_,(u j _).mpr ⟨t,q⟩,a.transfer (((sample_mem w).same hw).mono b)⟩
  refine Or.inr ⟨w,hw,fun r h => ?_⟩
  rintro ⟨s,m,g'⟩
  obtain ⟨t,d⟩ := (u j s).mp m
  let n := S (plus t (plus (lo s) (lo w)))
  have a : lo s ≤ n := ll (leP _ _) (ll (leQ _ _) (.inr (next _)))
  have b : lo w ≤ n := ll (leQ _ _) (ll (leQ _ _) (.inr (next _)))
  have c := agreeCyl (sample_mem (Cyl r n))
  apply l
  refine ⟨Cyl r n,by rw [Cyl,lo_tab]; exact b,h.transfer (c.mono b),t,?_,?_⟩
  · rw [Cyl,lo_tab]
    exact ltS.mpr (leP _ _)
  rw [d,hi_cp,Cyl,lo_tab]
  exact ⟨rfl,a,g'.transfer (c.mono a)⟩

private theorem joinedPC (u : Computes (bit x) a) (v : Computes (bit x) b) :
    Computes (bit x) (fun t => bit (join x (sample (a t))) (b t)) := by
  have d := (compDiv (bit x)).ap v
  apply (d.right.ifz ((Computes.self (bitIn x)).ap d.left) (samplePC u d.left)).cong
  intro i
  rcases parity (b i) with ⟨j,l|l⟩
  · simp only [l,div_even,lo_cp,hi_cp,ite_true]
    exact (join_spec x (sample (a i)) j).1.symm
  simp only [l,div_odd,lo_cp,hi_cp,ite_eq_right nz]
  exact (join_spec x (sample (a i)) j).2.symm

private theorem join_local {g r : Real M} (x : Real M) (h : Agree g r n) :
    Agree (join x g) (join x r) n := by
  intro j l
  rcases parity j with ⟨i,rfl|rfl⟩
  · exact ((join_spec x g i).1).trans (join_spec x r i).1.symm
  exact ((join_spec x g i).2.trans
    (h _ (llt (ll (leP _ _) (.inr (next _))) l))).trans (join_spec x r i).2.symm

private theorem check_table (u : Computes (bit x) a) (v : Computes (bit x) b) :
    Check (bit x) (fun t => Verified (join x (sample (a t))) (b t)) := by
  let f t := Cyl (join x (sample (a t))) (lo (b t))
  have p : Computes (bit x) f :=
    Computes.tab (r:=fun t => bit (join x (sample (a t)))) v.left
      (joinedPC (u.ap ident.left) ident.right)
  apply (RR.Internal.Joint.table_check p v).congr
  intro i
  exact (RR.Internal.Joint.verified_local (agreeCyl (sample_mem (f i)))).symm

private def Cert (x : Real M) (i w : N M) :=
  ∃ t, t < lo w ∧ HaltCert (join x (sample w)) i t

private theorem certPC (x : Real M) : Uniform x (Cert x) := by
  unfold Uniform Cert HaltCert
  apply checkSome _ ident.right.left
  exact (check_table ident.left.right ident.right.left).both (rowPC ident.right.left
    ident.left.left.left (ident.left.left.right.pair ident.right.right) (kon 0))

private theorem cert_sound (h : Cert x i w) (u : InCyl g w) : Halts (join x g) i := by
  obtain ⟨t,l,d,f⟩ := h
  have p := join_local x ((sample_mem w).same u)
  have lt := ll (RR.Internal.lo_le (lo t)) (ll (RR.Internal.lo_le t) (.inr l))
  exact ⟨t,(RR.Internal.Joint.verified_local (p.mono lt)).mp d,f⟩

private theorem extension_of_halt (h : Halts (join x g) i) (u : InCyl g w) :
    Extends (Cert x) i w := by
  obtain ⟨t,d,f⟩ := h
  let n := S (plus t (lo w))
  have a : lo w ≤ n := ll (leQ _ _) (.inr (next _))
  have l : t < n := ltS.mpr (leP _ _)
  have b := agreeCyl (sample_mem (Cyl g n))
  have lt := ll (RR.Internal.lo_le (lo t)) (ll (RR.Internal.lo_le t) (.inr l))
  refine ⟨Cyl g n,by rw [Cyl,lo_tab]; exact a,u.transfer (b.mono a),
    t,by rw [Cyl,lo_tab]; exact l,?_,f⟩
  exact (RR.Internal.Joint.verified_local ((join_local x b).mono lt)).mp d

/-- Deciding each internal halting question by a prefix of this very generic. -/
theorem jump_join (le : TLe x y) (gen : MeetsDense (jump y) g) :
    TLe (jump (join x g)) (join (jump x) g) := by
  let D := fun i w => Verdict (Cert x) i w ∧ InCyl g w
  have d : Check (bit (join (jump x) g)) (fun i => D (lo i) (hi i)) := by
    apply Check.both (P:=fun i => Verdict (Cert x) (lo i) (hi i))
      (Computes.trans (join_l _ _) (check_verdict (certPC x)))
    unfold InCyl
    apply checkEvery _ ident.right.left
    exact Check.eq (Computes.ap (join_r _ _) ident.right)
      (ident.left.right.look ident.right).bool
  obtain ⟨f,q,t⟩ := RR.Internal.choose_check (P:=D) d (deciding_hit (certPC x) le gen)
  have z : Uniform (join (jump x) g) (Cert x) :=
    Computes.trans ((le_jump x).trans (join_l _ _)) (certPC x)
  apply read_tape
  apply (z.read ident q).congr
  intro i
  rw [jump_spec]
  exact ⟨fun h => cert_sound h (t i).2,fun h =>
    (t i).1.resolve_right (fun n => n (extension_of_halt h (t i).2))⟩

def Coincides (x : Real M) (a : N M → Real M) (e : N M) :=
  ∃ s, e ≤ s ∧ RowMatches x (a s) e

theorem finite_coincidences (ml : MartinLof (join x g) r) :
    ∃ n, ∀ e, n ≤ e → ¬ Coincides x (fun _ => r) e := by
  have h : MartinLof x r := fun p W t => ml p W (Computes.trans (join_l _ _) t)
  obtain ⟨n,v⟩ := finite_rows h
  exact ⟨n,fun e l ⟨_,_,q⟩ => v e l q⟩

def ComputableApproximation (x r : Real M) (a : N M → Real M) :=
  Computes (bit x) (fun p => bit (a (lo p)) (hi p)) ∧
    ∀ j, ∃ n, ∀ s, n ≤ s → bit (a s) j = bit r j

/-- The internal jump equality in the interval corollary gives the result for
any representative and any prescribed generic in the model. -/
theorem prescribed {F : Real M → M.obj}
    (hj : RR.Internal.OnCone (fun b => F b = degree (jump b))) :
    RR.Internal.OnCone (fun b => ∀ y, F b = degree y →
      ∀ g, MeetsDense (jump y) g →
        TLe (jump (join b g)) (join (jump b) g) ∧
        TLe (join (jump b) g) (join y g) ∧
        ∀ v, F (join b g) = degree v →
        ∀ r, MartinLof (join b g) r → TLe r v →
          ComputableApproximation (join y g) r (fun _ => r) ∧
          ∃ n, ∀ e, n ≤ e → ¬Coincides b (fun _ => r) e) := by
  obtain ⟨c,hc⟩ := hj
  refine ⟨c,fun b hb y hy g hg => ?_⟩
  have hy' := ((degree_eq _ _).mp ((hc b hb).symm.trans hy)).1
  have h₁ := jump_join ((le_jump b).trans hy') hg
  have h₂ := join_le (hy'.trans (join_l y g)) (join_r y g)
  refine ⟨h₁,h₂,fun v hv r ml hr => ?_⟩
  have hj' := hc (join b g) (hb.trans (join_l b g))
  have hv' := ((degree_eq _ _).mp (hv.symm.trans hj')).1
  have rr := hr.trans (hv'.trans (h₁.trans h₂))
  exact ⟨⟨Computes.ap rr ident.right,fun _ => ⟨0,fun _ _ => rfl⟩⟩,
    finite_coincidences ml⟩

end FirstJump.GenericInternal
