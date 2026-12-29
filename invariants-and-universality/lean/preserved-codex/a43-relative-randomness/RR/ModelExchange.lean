import RR.ModelBallBound
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {r s a b : Real M} {c d n m h u v w z : N M} {f : Fn M}

theorem last_bit (r : Real M) (l : d ≤ n) :
    bit (sample (Cyl r (S d))) n = bit r d := by
  rw [sample_bit,Cyl,IU823FO.look,lo_tab,pred_s,(cut_le _ _).mpr l,pop,
    iter_zero _ (s:=fun _ x => hi x) (fun _ h => h.hi),IU823FO.tab,hi_cp,
    stack_s (bitIn _),lo_cp,bit_bool]

theorem filled_sample (e : extent c h ≤ d) (u : Level (S d) w) (z : N M) :
    let r := fill (sample w) (sample z) c h
    sample (Cyl r (S d)) = r := by
  intro r
  apply Real.by_bit
  intro i
  rcases total d i with l|l
  · rw [last_bit _ l]
    have v (t : N M) (y : d ≤ t) : ¬slot c h t :=
      fun q => nlt y (q.1.symm ▸ included e q.2)
    have a := (level_iff _ _).mp u
    have b := last_bit (sample w) l
    rw [← a] at b
    rw [show r = fill (sample w) (sample z) c h from rfl,fill_spec,fill_spec,
      ite_eq_right (v d (refl _)),ite_eq_right (v i l),b]
  exact ((agreeCyl (sample_mem (Cyl r (S d)))) i (trans l (next _))).symm

theorem fill_back (r : Real M) (z : N M) (c h : N M) :
    fill (fill r (sample z) c h) (sample (Cyl (column r c) h)) c h = r := by
  apply Real.by_bit
  intro i
  rw [fill_spec,fill_spec]
  by_cases v : slot c h i
  · rw [ite_eq_left v,← (agreeCyl (sample_mem (Cyl (column r c) h))) _ v.2,
      column_bit,← v.1]
  rw [ite_eq_right v,ite_eq_right v]

theorem fill_extract (r : Real M) (c : N M) (v : Level h z) :
    Cyl (column (fill r (sample z) c h) c) h = z := by
  apply Eq.trans _ ((level_iff _ _).mp v).symm
  apply cyl_eq
  intro i l
  simp only [column_bit,fill_spec,slot,hi_cp,l,and_self,ite_true]

theorem fill_other (r s : Real M) (c h : N M) (l : n ≠ c) :
    column (fill r s c h) n = column r n := by
  apply Real.by_bit
  intro i
  have t : ¬slot c h (cp n i) := fun q => l (cp_inj q.1).1
  rw [column_bit,fill_spec,ite_eq_right t,column_bit]

theorem fill_choice (p : Op M) (R T r s : Real M) (n h : N M) :
    safe (focus p) R T (fill r s (S n) h) n = safe (focus p) R T r n ∧
      Agree (clean (focus p) R T (fill r s (S n) h)) (clean (focus p) R T r) n ∧
      (safe (focus p) R T r n < h →
        bit (clean (focus p) R T (fill r s (S n) h)) n = bit s (safe (focus p) R T r n)) := by
  have y (i) : safe (focus p) R T (fill r s (S n) h) i = safe (focus p) R T r i := by
    rw [safe_focus,fill_other _ _ _ _ (Ne.symm (sn n)),← safe_focus]
  refine ⟨y n,fun j l => ?_,fun l => ?_⟩
  · rw [clean_bit,clean_bit,y,← column_bit,fill_other _ _ _ _ (ne_of_lt (ss.mpr l)),column_bit]
  simp only [clean_bit,y,fill_spec,slot,hi_cp,l,and_self,ite_true]

def change (f : Fn M) (c h d i z : N M) :=
  index f (pow d) (Cyl (fill (sample (f i)) (sample z) c h) d)
def old (f : Fn M) (c h i : N M) := Cyl (column (sample (f i)) c) h

theorem changeD (a : Inside f) (c h d : N M) (b : Num A i) (t : Num A j) :
    Num A (fun z => change f c h d (i z) (j z)) :=
  (FnV.fixed (index_in a _)).call
    (cylD (fillD (sampleD ((FnV.fixed a).call b)) (sampleD t) c h) (Num.const _))

theorem oldD (a : Inside f) (c h : N M) (b : Num A i) :
    Num A (fun z => old f c h (i z)) :=
  cylD (columnD (sampleD ((FnV.fixed a).call b)) (Num.const _)) (Num.const _)

theorem change_spec (g : Lists (Level (S d)) (pow (S d)) f) (e : extent c h ≤ d)
    (a : u < pow (S d)) (z : N M) :
    let i := change f c h (S d) u z
    i < pow (S d) ∧ sample (f i) = fill (sample (f u)) (sample z) c h := by
  have t := g.recovers (x:=Cyl (fill (sample (f u)) (sample z) c h) (S d)) ⟨_,rfl⟩
  exact ⟨t.1,(congrArg sample t.2).trans (filled_sample e (g.has a) z)⟩

theorem exchange_twice (g : Lists (Level (S d)) (pow (S d)) f) (e : extent c h ≤ d)
    (a : u < pow (S d)) (y : Level h z) :
    let i := change f c h (S d) u z
    change f c h (S d) i (old f c h u) = u ∧ old f c h i = z := by
  have t := change_spec g e a z
  dsimp only
  constructor
  · rw [change]
    rw [t.2,old,fill_back,← (level_iff _ _).mp (g.has a)]
    have v := g.recovers (g.has a)
    exact g.1 _ _ v.1 a v.2
  unfold old
  rw [t.2,fill_extract _ _ y]

end RR.Internal.Rounding
