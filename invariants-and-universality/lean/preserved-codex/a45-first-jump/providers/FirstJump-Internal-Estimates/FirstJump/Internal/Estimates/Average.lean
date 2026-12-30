import FirstJump.Internal.Estimates.Density

/-! The joint comparison cancels the selector factor exactly, for
every internal read width, output width and integer test table. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
variable {R B U : N M} {cr : Coins R} {cm : Coins B} {cu : Coins U}
  {T Z : Real M → Real M} {D : Real M → Prop} {v : Real M → N M}
  {q : Selector M} {a : Dyad M} {G : N M → N M → N M}

def row (cr : Coins R) (D : Real M → Prop) (v : Real M → N M) (g : Fn M) :=
  weighted R (fun i => D (point cr i)) (fun i => v (point cr i)) g

theorem Decoder.integrate (h : Decoder cr cm T D v) {t b : N M}
    (law : ∀ i, i < B → stretch (size (fiber D v i) cr.width) t ≤ b)
    {g : Fn M} (w : Inside g) :
    stretch (row cr D v g) t ≤ times b (sigma B g) := by
  have p : LocalPred M (fun i => D (point cr i)) := fun i => h.region (pointD cr i)
  have f := measured_in cr h.measured
  apply weighted_bound p f w (fun _ _ => h.range _)
  intro i t
  rw [fiber_realize h.region h.localD h.measured h.window]
  exact law i t

def raw (cr : Coins R) (cu : Coins U) (D : Real M → Prop) (v : Real M → N M)
    (q : Selector M) (G : N M → N M → N M) :=
  sigma U fun j => row cr (retain D q (point cu j)) v (fun i => G i j)

def average (cr : Coins R) (cu : Coins U) (D : Real M → Prop) (v : Real M → N M)
    (q : Selector M) (G : N M → N M → N M) :=
  stretch (raw cr cu D v q G) q.k

def norm₁ (B U : N M) (G : N M → N M → N M) :=
  sigma U fun j => sigma B fun i => G i j

theorem row_meas {P : Γ → Real M → Prop} {F : Γ → N M → N M}
    (p : ∀ {x : Γ × M.obj → Real M}, RV A.up x → IU823FO.D A.up (fun z => P z.1 (x z)))
    (m : Measured v) (g : FnV A F) (cr : Coins R) :
    Num A (fun z => row cr (P z) v (F z)) := by
  let x := pointD cr (Num.norm (V.last A))
  exact sigmaD (F:=fun z i => if P z (point cr i) then F z (v (point cr i)) else 0)
    (Num.const _) (Num.cond (p x) (g.up.call (m x)) (Num.const _))

theorem raw_in (d : Region M D) (m : Measured v) (g : Matrix G)
    (cr : Coins R) (cu : Coins U) (q : Selector M) :
    Inside (fun j => row cr (retain D q (point cu j)) v (fun i => G i j)) := by
  apply graph_exists
  let j := Num.norm (V.root M)
  exact row_meas (P:=fun z => retain D q (point cu (asN M z)))
    (F:=fun z i => G i (asN M z))
    (fun x => (d x).and (q.hitD x (pointD cu j.up))) m
    (g (Num.norm (V.last _)) j.up) cr

theorem raw_bound (h : Decoder cr cm T D v) (l : q.l ≤ cr.width) (cu : Coins U)
    (g : Matrix G) {t b : N M}
    (law : ∀ u i, i < B → stretch (size (fiber (retain D q u) v i) cr.width) t ≤ b) :
    stretch (raw cr cu D v q G) t ≤ times b (norm₁ B U G) := by
  have d := raw_in h.region h.measured g cr cu q
  have e : Inside (fun j => sigma B fun i => G i j) :=
    Matrix.total (f:=fun i j => G j i) (fun i j => g j i) B
  unfold raw norm₁
  rw [←sigma_stretch d,←sigma_times _ e]
  refine sigma_mono ?_ ?_ ?_
  · exact graph_exists (stretchD ((FnV.fixed d).call (Num.norm (V.root M))) (Num.const _))
  · exact graph_exists (timesD (Num.const _) ((FnV.fixed e).call (Num.norm (V.root M))))
  intro j _
  exact (h.keep l _).integrate (law _) (Matrix.row (f:=fun i j => G j i) (fun i j => g j i) j)

/-- For a marginal law the normalization 2^q.k remains on the right. -/
theorem marginal_average (h : Decoder cr cm T D v) (law : Marginal T a)
    (l : q.l ≤ cr.width) (cu : Coins U) (g : Matrix G) :
    stretch (average cr cu D v q G) (plus cm.width a.exp) ≤
      stretch (times (stretch a.num cr.width) (norm₁ B U G)) q.k := by
  unfold average
  rw [stretch_swap]
  exact stretch_mono _ (raw_bound h l cu g (fun u => (h.keep l u).marginal law))

/-- The matching second coordinate makes the factor 2^q.k cancel against
the bound on the joint rectangle. In particular k need not be standard. -/
theorem joint_average (h : Decoder cr cm T D v) (law : Joint T Z a)
    (l : q.l ≤ cr.width) (matchZ : q.Matches Z) (cu : Coins U) (g : Matrix G) :
    stretch (average cr cu D v q G) (plus cm.width a.exp) ≤
      times (stretch a.num cr.width) (norm₁ B U G) := by
  unfold average
  rw [←stretch_assoc]
  exact raw_bound h l cu g (h.joint law l matchZ)

end FirstJump.Internal.Estimates
