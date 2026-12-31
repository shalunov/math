import MartinLR.Wang.Stage
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Wang
open MartinLR.Hyp RR.Internal
open IU8114.Finite
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {o a z : Real M} {p q c d l h : Fn M} {u₁ u₂ : N M}
variable {B C L : Γ → N M} {Z : Γ → Real M}
open Computes

variable {d₁ d₂ : Fn M}

theorem compactPC {P : N M → Real M → Prop}
    (b : Computes s p) (l : ∀ i, Local (p i) (P i))
    (d : Check s (fun i => P (lo i) (sample (hi i)))) :
    Check s (fun i => ∃ y, P i y) := by
  apply (checkSome (T:=fun i w => P i (sample w)) d (lastWordPC b).succ).congr
  intro i
  constructor
  · rintro ⟨w,_,h⟩
    exact ⟨_,h⟩
  rintro ⟨a,u⟩
  exact ⟨Cyl a (p i),ltS.mpr (level_le _ _ ⟨a,rfl⟩),l _ _ _ (agreeCyl (sample_mem _)) u⟩

theorem goodPC (u : Computes s f) (t : Computes s p) (a : Computes s q) :
    Check s (fun v => Good f (p v) (sample (q v))) := by
  have k := Computes.tab (r:=fun i => bit (sample (q (lo i)))) (ident (o:=s)).right
    (samplePC (a.ap ident.left.left) ident.right)
  apply Check.congr (checkEvery (T:=fun i j => f (Cyl (sample (q i)) j) ≠ 0)
    (Check.eq (u.ap k) (kon 0)).neg t.succ)
  exact fun _ => forall_congr' fun _ => imp_congr ltS Iff.rfl

theorem prevPC (u : TLe o x) (i : Computes (bit x) p) (t : Computes (bit x) q)
    (a : Computes (bit x) c) (b : Computes (bit x) d) :
    Check (bit x) (fun v => Prev o (p v) (q v) (sample (c v)) (sample (d v))) := by
  apply checkEvery _ t
  exact impliesPC (check_lt u ident.right.left (i.ap ident.left))
    (Check.eq (samplePC (a.ap ident.left) ident.right) (samplePC (b.ap ident.left) ident.right))

theorem livePC (u : TLe o x) (v : Computes (bit x) f) (i : Computes (bit x) p)
    (t : Computes (bit x) q) (a : Computes (bit x) c) (b : Computes (bit x) d) :
    Check (bit x) (fun z => Live f o (p z) (q z) (sample (c z)) (sample (d z))) :=
  (goodPC v t b).both (prevPC u i t a b)

theorem samePC (i : Computes s p) (t : Computes s q) (a : Computes s c) (b : Computes s d) :
    Check s (fun z => Same (p z) (q z) (sample (c z)) (sample (d z))) := by
  apply checkEvery _ t
  have w := (i.ap ident.left).pair ident.right
  exact Check.eq (samplePC (a.ap ident.left) w) (samplePC (b.ap ident.left) w)

theorem smallerPC (i : Computes s p) (t : Computes s q) (a : Computes s c) (b : Computes s d) :
    Check s (fun z => Smaller (p z) (q z) (sample (c z)) (sample (d z))) := by
  apply checkSome _ t
  have w := (i.ap ident.left).pair ident.right
  exact (samePC (i.ap ident.left) ident.right (a.ap ident.left) (b.ap ident.left)).both
    ((Check.eq (samplePC (a.ap ident.left) w) (kon 0)).both
      (Check.eq (samplePC (b.ap ident.left) w) (kon 1)))

theorem beatenPC (u : TLe o x) (v : Computes (bit x) f) (i : Computes (bit x) p)
    (n : Computes (bit x) q) (t : Computes (bit x) c)
    (a : Computes (bit x) d₁) (b : Computes (bit x) d₂) :
    Check (bit x) (fun z => Beaten f o (p z) (q z) (c z) (sample (d₁ z)) (sample (d₂ z))) := by
  apply compactPC (P:=fun z y => Live f o (p z) (c z) (sample (d₁ z)) y ∧
      Smaller (p z) (q z) y (sample (d₂ z))) (t.add (i.pair n))
  · exact fun _ _ _ h a => ⟨live_local a.1 (h.mono (leP _ _)),
      smaller_local a.2 (same_local (leQ _ _) h)⟩
  exact (livePC u v (i.ap ident.left) (t.ap ident.left) (a.ap ident.left) ident.right).both
    (smallerPC (i.ap ident.left) (n.ap ident.left) ident.right (b.ap ident.left))

theorem firstPC (u : TLe o x) (v : Computes (bit x) f) (i : Computes (bit x) p)
    (n : Computes (bit x) q) (t : Computes (bit x) c) (a : Computes (bit x) d) :
    Check (bit x) (fun z => First f o (p z) (q z) (c z) (sample (d z))) :=
  (goodPC v t a).both (beatenPC u v i n t a a).neg

theorem beat_move (h : Prev o i t a b) (v : Same i n y z)
    (l : Beaten f o i n t b y) : Beaten f o i n t a z := by
  obtain ⟨w,u,j,g,r,b',z'⟩ := l
  exact ⟨w,prev_move h u,j,g,fun k d => (r _ d).trans (v k (trans d g)),b',
    (v _ g).symm.trans z'⟩

def Refute (f : Fn M) (o : Real M) (j b w : N M) (y : Real M) :=
  Live f o (lo j) (lo w) (sample w) y ∧
  ¬Beaten f o (lo j) (S (hi j)) (lo w) (sample w) y ∧ bit y j ≠ b

def markDelta (f : Fn M) (o : Real M) (j k w : N M) :=
  hi k ≤ lo w ∧ ∃ y, Refute f o j (lo k) w y

theorem markPC (u : TLe o x) (v : Computes (bit x) f) : Tri x (markDelta f o) := by
  intro a b c j k w
  apply (Check.le k.right w.left).both
  apply compactPC (P:=fun z => Refute f o (a z) (lo (b z)) (c z))
    (w.left.add (j.left.pair j.right.succ))
  · intro t r s h l
    have p := same_local (leQ _ _) h
    refine ⟨live_local l.1 (h.mono (leP _ _)),
      fun d => l.2.1 (beat_move (fun _ _ _ => rfl) (fun _ m => (p _ m).symm) d),?_⟩
    have e := p (hi (a t)) (next _)
    rw [lohi] at e
    exact fun q => l.2.2 (e.trans q)
  have m := j.ap ident.left
  have g := w.ap ident.left
  exact (livePC u v m.left g.left g ident.right).both
    ((beatenPC u v m.left m.right.succ g.left g ident.right).neg.both
      (Check.eq (samplePC ident.right m) (k.ap ident.left).left).neg)

theorem prev_lower (o : Real M) (a : Real M) (i n : N M) :
    Prev o i n (sample (Cyl (lower o a i) n)) a :=
  fun j u v => (agreeCyl (sample_mem _) j u).symm.trans (lowerBit v _)

theorem at_stage (h : First f o (lo j) (S (hi j)) t a) (b : N M) :
    (∃ y, Refute f o j b (Cyl (lower o a (lo j)) t) y) ↔ bit a j ≠ b := by
  let w := Cyl (lower o a (lo j)) t
  have p := prev_lower o a (lo j) t
  have e : lo w = t := lo_tab _ _
  have r : Prev o (lo j) t a (sample w) := fun _ l v => (p _ l v).symm
  constructor
  · rintro ⟨y,q,d,u⟩
    rw [show lo (Cyl (lower o a (lo j)) t) = t from e] at q d
    have v := prev_move r q
    have c : Same (lo j) (S (hi j)) a y := (same_iff _ _ _ _).mpr
      ⟨fun s => d ⟨a,⟨h.1,p⟩,s⟩,fun s => h.2 ⟨y,v,s⟩⟩
    have b := c (hi j) (next _)
    rw [lohi] at b
    exact fun e => u (b.symm.trans e)
  intro t
  refine ⟨a,?_,?_,t⟩
  · rw [show lo (Cyl (lower o a (lo j)) _) = _ from e];exact ⟨h.1,p⟩
  rw [show lo (Cyl (lower o a (lo j)) _) = _ from e]
  exact fun s => h.2 (beat_move r (fun _ _ => rfl) s)

theorem mark_decision {P : Real M → Prop} (u : Inside f)
    (p : ∀ z, P z ↔ ∀ n, f (Cyl z n) ≠ 0) (v : Marks.Minimum (bits o) P a) :
    Decision o a (markDelta f o) := by
  intro j b
  obtain ⟨s,t⟩ := stabilizes u p v (lo j) (S (hi j))
  have l (n) (g : s ≤ n) := at_stage (first_mono t g (fun i _ => (p a).mp v.1 i)) b
  have w (n) : lo (Cyl (lower o a (lo j)) n) = n := lo_tab _ _
  constructor
  · rintro q
    refine ⟨s,?_⟩
    rintro ⟨n,h,d⟩
    rw [hi_cp,w] at h
    rw [lo_cp] at d
    exact (l n h).mp d q
  rintro ⟨k,g⟩
  apply Classical.byContradiction
  intro d
  apply g
  exact ⟨plus s k,by rw [hi_cp,w];exact leQ _ _,by rw [lo_cp];exact (l _ (leP _ _)).mpr d⟩

theorem minimum_le {P : Real M → Prop} (h : Full o) (u : TLe o x)
    (p : Marks.Effective x P) (v : Marks.Minimum (bits o) P a) :
    TLe a (hierarchy o x) ∧ ∀ k, TLe (lower o a k) (join x (lower o (columns o x) k)) := by
  obtain ⟨f,c,g⟩ := p
  have d := mark_decision c.1 g v
  exact ⟨reduce h u (markPC u c) (colReadPC x) d (col_read h x),
    reduce_before h u (markPC u c) (colReadPC x) d (col_read h x)⟩

end MartinLR.Wang
