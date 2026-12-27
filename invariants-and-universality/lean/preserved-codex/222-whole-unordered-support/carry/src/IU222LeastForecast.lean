import IU222NestedForecast
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M}
variable {a b c d j u v w : N M} {y : Real M}

theorem cross_less (e : weighted c b ≤ weighted a d)
    (v : 0 < d) {m n : N M} (z : weighted a n < weighted b m) :
    weighted c n < weighted d m := by
  have t := llt (wt_monoL n e) (by
    rw [wt_swap a]
    exact (by rw [wt_comm _ d]; exact wt_strict v z :
      weighted (weighted a n) d < weighted d (weighted b m)))
  rw [wt_swap c,wt_comm (weighted c n) b,wt_comm d (weighted b m),wt_swap b m,wt_assoc b d] at t
  exact (split_lt _ _).resolve_right fun g => nlt (wt_monoR b g) t

theorem above_den {T : N M → Real M → Prop}
    (h : EventuallyAbove P X Y T u w a b y) : 0 < b := by
  obtain ⟨c,d,m,e,_⟩ := h
  exact (zle _).resolve_left fun z => by rw [← z,wt_zero] at e; exact lt0 _ e

theorem above_down {T : N M → Real M → Prop}
    (h : EventuallyAbove P X Y T u w a b y) (l : 0 < d) (e : weighted c b ≤ weighted a d) :
    EventuallyAbove P X Y T u w c d y := by
  
  obtain ⟨r,s,m,g,z⟩ := h
  exact ⟨r,s,m,cross_less e l g,z⟩

def Better (P : Real M → Prop) (X Y : Real M → Real M) (b d j w : N M)
    (y : Real M) (u v : N M) :=
  ∀ a t, EventuallyAbove P X Y (digitTest X) (digitQuery b d j u) w a t y →
    EventuallyAbove P X Y (digitTest X) (digitQuery b d j v) w a t y

theorem better_total (P : Real M → Prop) (X Y : Real M → Real M)
    (b d j w : N M) (y : Real M) (u v : N M) :
    Better P X Y b d j w y u v ∨ Better P X Y b d j w y v u := by
  apply or_iff_not_imp_left.mpr
  intro bad
  obtain ⟨a,t⟩ := not_forall.mp bad
  obtain ⟨z,f⟩ := not_forall.mp t
  have h : EventuallyAbove P X Y (digitTest X) (digitQuery b d j u) w a z y :=
    byContradiction fun g => f (fun p => (g p).elim)
  intro c e q
  rcases total (weighted c z) (weighted a e) with l|l
  · exact above_down h (above_den q) l
  exact (f (fun _ => above_down q (above_den h) (.inr l))).elim

theorem betterD (p : Region M P) (x : SignalD M X) (t : SignalD M Y)
    (b d : N M) {j w u v : Γ → N M} {y : Γ → Real M} (a : Num A j) (l : Num A w)
    (z : RV A y) (g : Num A u) (m : Num A v) :
    D A (fun i => Better P X Y b d (j i) (w i) (y i) (u i) (v i)) := by
  apply D.allN; apply D.allN
  let c := (Num.norm (V.last A)).up
  let e := Num.norm (V.last A.up)
  let h := (Num.const b).cp (Num.const d) (A:=A)
  exact (aboveD p x t (digitTests x) (h.cp (a.cp g)).up.up l.up.up c e z.up.up).imp
    (aboveD p x t (digitTests x) (h.cp (a.cp m)).up.up l.up.up c e z.up.up)

def TopWord (P : Real M → Prop) (X Y : Real M → Real M) (b d j w : N M)
    (y : Real M) (u : N M) :=
  Level d u ∧ ∀ v, Level d v → Better P X Y b d j w y v u

def bestWord (P : Real M → Prop) (X Y : Real M → Real M) (b d j w : N M)
    (y : Real M) := minim (TopWord P X Y b d j w y)

theorem topD (p : Region M P) (x : SignalD M X) (t : SignalD M Y)
    (b d : N M) {j w u : Γ → N M} {y : Γ → Real M} (a : Num A j) (l : Num A w)
    (z : RV A y) (g : Num A u) :
    D A (fun i => TopWord P X Y b d (j i) (w i) (y i) (u i)) := by
  let v := Num.norm (V.last A)
  exact (levelD (Num.const _) g).and (D.allN ((levelD (Num.const _) v).imp
    (betterD p x t _ _ a.up l.up z.up v g.up)))

theorem bestD (p : Region M P) (x : SignalD M X) (t : SignalD M Y)
    (b d : N M) {j w : Γ → N M} {y : Γ → Real M} (a : Num A j) (l : Num A w) (z : RV A y) :
    Num A (fun i => bestWord P X Y b d (j i) (w i) (y i)) :=
  minD (P:=fun i => TopWord P X Y b d (j i) (w i) (y i))
    (topD p x t _ _ a.up l.up z.up (Num.norm (V.last _)))

theorem best_spec (p : Region M P) (x : SignalD M X) (t : SignalD M Y)
    (b d j w : N M) (y : Real M) :
    Smallest (TopWord P X Y b d j w y) (bestWord P X Y b d j w y) := by
  apply min_spec (fun u => topD p x t _ _ (Num.const _) (Num.const _) (RV.const _) u)
  obtain ⟨k,l⟩ := (level_count d).bounded
  let Good := fun m => ∃ u, Level d u ∧
    ∀ v, v < m → Level d v → Better P X Y b d j w y v u
  have a : Good k := by
    apply D.ind (r:=Good) _ _ _ k
    · apply D.exN
      let u := Num.norm (V.last (base M))
      let v := Num.norm (V.last (base M).up)
      exact (levelD (Num.const _) u).and (D.allN
        ((v.lt (Num.norm (V.root _)).up.up).imp ((levelD (Num.const _) v).imp
          (betterD p x t _ _ (Num.const _) (Num.const _) (RV.const _) v u.up))))
    · exact ⟨_,⟨y,rfl⟩,fun _ g => (lt0 _ g).elim⟩
    rintro m ⟨u,h,c⟩
    by_cases z : Level d m ∧ Better P X Y b d j w y u m
    · refine ⟨m,z.1,fun v r a s e i => ?_⟩
      rcases ltS.mp r with rfl|q
      · exact i
      exact z.2 _ _ (c _ q a s e i)
    refine ⟨u,h,fun v r a => ?_⟩
    rcases ltS.mp r with rfl|q
    · exact (better_total _ _ _ _ _ _ _ _ _ _).resolve_left (fun e => z ⟨a,e⟩)
    exact c _ q a
  obtain ⟨u,h,c⟩ := a
  exact ⟨u,h,fun v r => c _ (l _ r) r⟩

end IU222FO.Decode
