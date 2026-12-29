import RR.ModelIncrement

/-! Keep the required prefix length fixed while refining both the test
horizon and the source grid. This quantifier order permits approximation
of the open sections after the failure cylinder has been found. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing Joint
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M}
variable {B R H E L D : Real M} {g : Real M → Real M} {p q : Op M}
variable {n d k l a m u v : N M} {f : Fn M}

def paste (r s : Real M) (n : N M) :=
  tape (fun j => if j < n then bit r j else bit s (cut j n))

theorem pasteD (r : RV A x) (s : RV A y) (n : N M) : RV A (fun z => paste (x z) (y z) n) := by
  apply FnV.tape
  let j := Num.norm (V.last A)
  exact Num.cond (j.lt (Num.const n)) (bitD r.up j) (bitD s.up (j.cut (Num.const _)))

theorem paste_bit (r s : Real M) (n j : N M) :
    bit (paste r s n) j = if j < n then bit r j else bit s (cut j n) := by
  let t := Num.norm (V.root M)
  have h : Inside (fun i => if i < n then bit r i else bit s (cut i n)) :=
    graph_exists (Num.cond (t.lt (Num.const n)) (bitD (RV.const r) t)
      (bitD (RV.const s) (t.cut (Num.const _))))
  rw [paste,h.bit_tape]
  split <;> exact bit_bool _ _

theorem paste_prefix (r s : Real M) (n : N M) : Agree r (paste r s n) n := by
  intro i l
  rw [paste_bit,ite_eq_left l]

theorem paste_inj (r : Real M) (i : Level m u) (j : Level m v)
    (h : Cyl (paste r (sample u) n) (plus n m) =
      Cyl (paste r (sample v) n) (plus n m)) : u = v := by
  have y := agreeCyl (a:=paste r (sample u) n) (b:=paste r (sample v) n) (n:=plus n m)
    (by rw [h]; exact own _ _)
  have t : Agree (sample u) (sample v) m := by
    intro z e
    have l := y _ (strictR n e)
    rwa [paste_bit,paste_bit,ite_eq_right (nlt (leP _ _)),ite_eq_right (nlt (leP _ _)),
      Exit.cut_plus] at l
  exact ((level_iff _ _).mp i).trans ((cyl_eq t).trans ((level_iff _ _).mp j).symm)

theorem terminal_extensions (nd : n ≤ d) (h : Inside f) (e : Lists (Level d) (pow d) f)
    (c : Consistent p R) (z : ∀ x, stage H k n x → Timed B R q p k n x) (m : N M) :
    stretch (size (stage H k n) d) m ≤
      count (Pairs (cellAt B R q p f k (plus n m) n) (pow d)) := by
  let j := index f (pow d)
  let out := fun w => selected p R (sample w)
  let t := fun w => cp (j (lo w)) (Cyl (paste (out (lo w)) (sample (hi w)) n) (plus n m))
  let i := Num.norm (V.root M)
  have a : Inside t := graph_exists (((FnV.fixed (index_in h _)).call i.lo).cp
    (cylD (pasteD (selectedD p R (sampleD i.lo)) (sampleD i.hi) n) (Num.const _)))
  have b : SeqDef M (cellAt B R q p f k (plus n m) n) := cell_def B R q p h k (plus n m) n
  apply (copy_count (slice_local (stageR H k n) d) (size_card (stageR H k n) d) m).le
    (counted (SeqDef.row (pairsD b) _)
      (pairs_bound (cell_level B R q p f k (plus n m) n) _)) a
  · rintro _ ⟨_,w,rfl,⟨r,rfl,hx⟩,_⟩
    have y := e.recovers (x:=Cyl r d) ⟨r,rfl⟩
    simp only [t,lo_cp,hi_cp,j]
    refine ⟨_,_,rfl,y.1,?_⟩
    unfold cellAt
    rw [y.2]
    have l := paste_prefix (out (Cyl r d)) (sample w) n
    refine ⟨_,rfl,l,stage_mono (leP _ _) _ (stageL _ _ _ _ _ l (timed_hit c (z _ ?_)))⟩
    exact stageL H k n r _ ((agreeCyl (sample_mem _)).mono nd) hx
  rintro _ _ ⟨_,w,rfl,⟨r,rfl,_⟩,iw⟩ ⟨_,y,rfl,⟨s,rfl,_⟩,iy⟩ l
  simp only [t,lo_cp,hi_cp] at l
  obtain ⟨u,v⟩ := cp_inj l
  have q : Cyl r d = Cyl s d := (e.recovers (x:=Cyl r d) ⟨r,rfl⟩).2.symm.trans
    ((congrArg f u).trans (e.recovers (x:=Cyl s d) ⟨s,rfl⟩).2)
  rw [q] at v ⊢
  rw [paste_inj _ iw iy v]

def PersistentStep (B R : Real M) (q p : Op M) (l n : N M) :=
  ∀ m a f, Inside f → Lists (Level (plus n a)) (pow (plus n a)) f →
    Expensive (average B R q p f (ev l) (plus n m) (plus n a))
      (pow (plus (plus n a) (plus n m))) l n

theorem persistent (b : ∀ x, Budget (readings (pull q) B x))
    (c : Consistent p R) (y : S k ≤ n)
    (v : ∀ x, stage H (ev (S k)) n x → Timed B R q p (ev (S k)) n x)
    (z : pow n < stretch (charge H (ev (S k)) n) k) :
    PersistentStep B R q p (S k) n := by
  intro m a f h e
  have t := terminal_extensions (leP _ _) h e c v m
  rw [size_scale (stageR _ _ _) (stageL _ _ _)] at t
  apply excess (average_in B R q p h _ _ _) y (average_start h _ _ _ b R p)
  have w := stretch_lt n (stretch_lt m (stretch_lt a z))
  rw [stretch_swap (charge H _ _) k,stretch_swap _ k m,stretch_swap _ k n] at w
  have r : pow (plus (plus n a) (plus n m)) = stretch (stretch (stretch (pow n) a) m) n := by
    unfold pow
    rw [stretch_assoc 1 (plus n a),stretch_assoc 1 n a,stretch_assoc _ n m,stretch_swap _ n m]
  rw [average,r]
  exact tll w (stretch_mono k (stretch_mono n t))

end RR.Internal.Consumer
