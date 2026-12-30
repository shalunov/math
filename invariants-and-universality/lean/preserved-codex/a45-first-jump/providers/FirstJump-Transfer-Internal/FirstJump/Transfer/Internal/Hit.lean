import FirstJump.Transfer.Internal.Mass

/-! The image captures the target even on the boundaries of cylinders. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {a b f x : Fn M} {z r y U V : Real M} {i j k m n w : N M}

theorem endpoint (u : Computes f a) (v : Computes f b) (h : Name z a)
    (l : ∀ n, clock a b k n ≤ rank r (plus n k)) (s : N M) :
    plus (rank z s) (clock a b k s) < plus (a s) (S (rank r (plus s k))) := by
  obtain ⟨d,hz⟩ := h.near s
  have upper := rank_grow r (next (rank r (plus s k))) d
  have down := l (plus s d)
  rw [IU821FO.add_assoc,comm d k,← IU821FO.add_assoc] at down
  have e := clock_slope u v h k s d
  apply (total _ _).resolve_left
  intro t
  have g := stretch_mono d t
  rw [stretch_add,stretch_add] at g
  have j := llt down upper
  simp only [plus_eq] at j e hz g
  grind

theorem full_above (l : plus i w ≤ pow m) (t : 0 < w)
    (s : ∀ x, window m i w x → OpenAt U j x) :
    Above U j (window m i w) m w := by
  have a : Region M (window m i w) := windowR m i w
  have d : ChoiceDef M (stage U j) := fun n x => stageD (RV.const _) (Num.const _) n x
  obtain ⟨n,g⟩ := compact_inside a (windowL _ _ _) d (stageL U j)
    (fun _ _ q => stage_mono q) (fun x e => (covered _ _ _).mp (s x e))
  let p := plus m n
  have h := size_mono a (Q:=fun x => stage U j p x ∧ window m i w x)
    (fun u => (stageR _ _ _ u).and (a u)) (plus m n) (fun x e => ⟨g x e,e⟩)
  rw [size_scale a (windowL _ _ _),window_size l] at h
  refine ⟨p,leP _ _,tll ?_ (stretch_mono (S m) h)⟩
  rw [stretch_s,← stretch_assoc,comm n m]
  have u := stretch_lt (plus m n) t
  rw [zero_stretch] at u
  have t := strictR (stretch w (plus m n)) u
  rw [p0] at t
  exact t

theorem agrees {p d : N M} (l : stretch (rank r p) d ≤ i)
    (e : plus i w = S (rank r (plus p d))) {x : Real M}
    (g : window (plus p d) i w x) : Agree r x p := by
  have q := g.2
  rw [e] at q
  have a := (rankLe x p d _).mp (ll l g.1)
  have b := ltS.mp ((rankLt x p d _).mp (llt (ltS.mp q) (rank_grow r (next _) d)))
  apply agreeCyl
  rw [rank_inj (anti a b)]
  exact own _ _

theorem hit (u : Computes f a) (v : Computes f b) (ha : Name z a) (hb : Name r b)
    (l : ∀ n, clock a b k n ≤ rank r (plus n k)) (g : OpenAt U (shift j k) r) :
    shiftOpen (clock a b k) a k U j z := by
  obtain ⟨p,hp⟩ := openO U _ _ g
  obtain ⟨n,hn⟩ := hb.near p
  let s := S (plus p n)
  let t := S (rank r (plus s k))
  let w := cut t (clock a b k s)
  have eq : plus (clock a b k s) w = t := cut_eq (le_of_lt (llt (l s) (next _)))
  have pos : 0 < w := by
    apply (total _ _).resolve_left
    intro h
    rw [anti h (zle _),p0] at eq
    have d : clock a b k s < t := llt (l s) (next _)
    exact nlt (Or.inl eq.symm) d
  have r0 : plus s k = plus p (plus n (S k)) := by
    rw [show s = _ from rfl,sp,ps,ps,IU821FO.add_assoc]
  have q : stretch (rank r p) (plus n (S k)) ≤ clock a b k s := by
    rw [stretch_assoc]
    exact ll (stretch_mono _ hn) (clock_b u.1 v.1 _ _)
  refine ⟨cp s w,?_⟩
  simp only [eligible,valid,depth,source,target,lo_cp,hi_cp]
  refine ⟨⟨pos,full_above (eq ▸ Sle.mpr (rank_bound r (plus s k))) pos ?_⟩,ha.low s,?_⟩
  · intro x hx
    unfold t at eq
    rw [r0] at eq hx
    exact hp x (agrees q eq hx)
  have o := endpoint u v ha l s
  unfold t at eq
  rw [← eq] at o
  simp only [plus_eq] at o ⊢
  grind

end FirstJump.Transfer.Internal
