import FirstJump.Transfer.Internal.Charges

/-! From the internal longest-interval estimate to the test budget. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {a b f x : Fn M} {z r y U V : Real M} {i j k m n w : N M}

theorem mass6 (u : Computes f a) (v : Computes f b) (h : Name z a)
    (e : ∀ j x, OpenAt V j x ↔ shiftOpen (clock a b k) a k U j x) (j m : N M) :
    ∃ n, m ≤ n ∧ size (stage V j m) n ≤ stretch (six (charge U (shift j k) n)) k := by
  let x := clock a b k
  have t := clockIn u v k
  have p : LocalPred M (eligible k U (source x k) valid (depth k) hi j) := eligibleL (P:=valid) (sourceD t k) (ident.left.add (kon (o:=x) k)).1
    (ident (o:=x)).right.1 (fun z => (Num.const 0).lt z.hi) U j k
  obtain ⟨bnd,cover⟩ := limit_family (targetD u.1) (ident (o:=x)).left.1
    (fun _ => windowL _ _ _) p (stageR V j m) (stageL V j m)
    (fun r q => (e j r).mp (stage_open r q))
  obtain ⟨n,hm,hc⟩ := common_mesh t U k (shift j k) bnd m
  let N := plus n k
  let P := indices U x k j bnd
  have cp : ∀ i, P i → cert U x k (shift j k) i N := fun i g => hc i g.1 g.2.2
  have l : ∀ i, P i → lo i ≤ n := fun i g => depth_bound (cp i g)
  have pl : LocalPred M P := indicesL t U k j bnd
  have pb : Bounded P := ⟨bnd,fun _ h => h.1⟩
  have gr := greedy pl pb (ticksL (stageR U (shift j k) N) N) (ticksB _ _)
    (inputIn t n) (outputIn u.1 n k) (widthIn n) (aligned u v h l k)
    (fun _ p => width_pos p.2.1 n) (fun _ p => cost_at (cp _ p))
  rw [(ticksC (stageR U (shift j k) N) N).value] at gr
  refine ⟨N,ll hm (leP n k),ll ?_ gr⟩
  apply (ticksC (stageR V j m) N).subset (unionC pl pb (outputIn u.1 n k) (wideIn (widthIn n) k))
  rintro _ ⟨r,s,rfl⟩
  obtain ⟨i,hb,bp,h⟩ := cover r s
  exact ⟨i,⟨hb,bp⟩,(target_refine (l i ⟨hb,bp⟩) a k r).mp h⟩

theorem transport_budget (u : Computes f a) (v : Computes f b) (h : Name z a) (budget : Budget U)
    (e : ∀ j x, OpenAt V j x ↔ shiftOpen (clock a b k) a k U j x) : Budget V := by
  intro j m
  obtain ⟨n,l,q⟩ := mass6 u v h e j m
  exact clopen_cost (stageR V j m) (stageL V j m) (stageR V j m) ((stageL V j m).upward l)
    (fun _ => id) (shift_cost q (budget _ _))

end FirstJump.Transfer.Internal
