import IU8111Exhaustion

/-! A computable play of all the bans, and exact recovery of the input
degree against any escape strategy computed by that same oracle. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


def transmit (b : Real M) (h u : Fn M) (n : N M) :=
  if n = 0 then lo (h (u 0)) else
    cp (bit b (pred n)) (cp (u n) (cp (lo (h (u n))) (lo (h (u (pred n))))))

variable {h u d s : Fn M} {U b : Real M} {k a : N M} {F : M.obj}

theorem transmitPC (v : Computes (bit b) h) (r : Computes (bit b) u) :
    Computes (bit b) (transmit b h u) :=
  open Computes in
    ident.ifz (kon _) (((self (bitIn b)).ap ident.prev).pair
      (r.pair ((v.ap r).left.pair ((v.ap (r.ap ident.prev)).left))))

theorem transmit_bits (b : Real M) (h u : Fn M) :
    responseBits (transmit b h u) = bit b := by
  funext i
  simp only [responseBits,transmit,ite_eq_right (sn _),lo_cp,pred_s]

theorem transmit_start (b : Real M) (h u : Fn M) :
    transmit b h u 0 = lo (h (u 0)) := ite_eq_left rfl

theorem transmit_later (b : Real M) (u : Fn M)
    (v : ∀ n, ExactMask (lo (h n)) n (stage U 0 n)) (i : N M) :
    ExactMask (later (transmit b h u) i) (u (S i)) (Tail U 0 (u i) (u (S i))) := by
  let t := cp (u (S i)) (cp (lo (h (u (S i)))) (lo (h (u i))))
  have e : Diff t = Tail U 0 (u i) (u (S i)) := by
    funext x; apply propext
    simp only [Diff,t,lo_cp,hi_cp,Tail,(v _).bans (stageL _ _ _) x]
  have r := clip_spec t
  rw [e,show lo t = u (S i) from lo_cp _ _] at r
  simp only [later,transmit,ite_eq_right (sn _),hi_cp,pred_s]
  exact r

theorem transmit_legal (b : Real M) (v : ∀ n, ExactMask (lo (h n)) n (stage U 0 n))
    (e : ∀ i, Digit U i (d i)) (l : Cap U k a) :
    LegalPlay k a (transmit b h (schedule U d k)) := by
  constructor
  · rw [transmit_start]
    exact initial_cap l (v _)
  intro i
  obtain ⟨locality,cost⟩ := tail_all e k i (schedule U d k (S i))
  exact (transmit_later b _ v i).legal (tailR _ _ _ _) locality cost

theorem transmit_covers (b : Real M) (v : ∀ n, ExactMask (lo (h n)) n (stage U 0 n))
    (e : ∀ i, Digit U i (d i)) (k : N M) (r : Inside (schedule U d k))
    (x : Real M) (w : OpenAt U 0 x) : Trapped (transmit b h (schedule U d k)) x := by
  let y := schedule U d k
  obtain ⟨m,g⟩ := (covered U x 0).mp w
  obtain ⟨i,t,l⟩ := Machine.least (P:=fun n => stage U 0 (y n) x)
    (stageD (RV.const U) (Num.const 0) ((FnV.fixed r).call (Num.norm (V.root M))) (RV.const x))
    ⟨m,stage_mono (leP _ _) x g⟩
  rcases casesN i with rfl|⟨j,rfl⟩
  · left
    rw [transmit_start]
    exact ((v _).bans (stageL _ _ _) x).mpr t
  right
  exact ⟨j,((transmit_later b y v j).bans (tail_all e k j (y (S j))).1 x).mpr
    ⟨t,l j (next j)⟩⟩

theorem refute_escape (w : Escapes M F k a s) (c : Computes (bit b) s)
    (l : LocalCap M F b k a) : False := by
  obtain ⟨U,cover,⟨⟨h,v,n⟩,⟨d,r,e⟩⟩,cap⟩ := l
  have counts : Computes (bit b) (charge U 0) := v.right.cong (fun i => (n i).2)
  have sch := schedulePC counts r e k
  let p := transmit b h (schedule U d k)
  have hp : Computes (bit b) p := transmitPC v sch
  have hq := computeRunII c hp
  have bad := w (graphOf p) (graphOf (runII s p))
  rw [hp.1.graph.fun_eq,hq.1.graph.fun_eq] at bad
  apply bad (playsII c.1 hp.1)
  refine ⟨transmit_legal b (h:=h) (fun i => (n i).1) e cap,fun x t => ?_⟩
  unfold Member at t
  rw [escape_degree c hp (transmit_bits _ _ _)] at t
  exact transmit_covers b (h:=h) (fun i => (n i).1) e k sch.1 x (cover x t)

end IU8111
