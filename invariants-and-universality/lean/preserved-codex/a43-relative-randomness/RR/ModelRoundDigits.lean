import RR.ModelChoiceTape
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart OpenMass Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {f g : Fn M} {i p j a : N M} {Z : Real M}

def coordinate (i : N M) := cp i (cp 0 (cp 0 (cp 0 0)))

theorem coordinatePC (h : Computes (Null M) f) :
    Computes (Null M) (fun i => coordinate (f i)) := h.pair (kon _)

def Cube (f : Fn M) := ∀ i n, lo (f (cp i n)) ≤ pow n

def FitsDigit (Z : Real M) (i p a : N M) :=
  (a = 0 ∨ BoundAt Z (coordinate i) 1 a p) ∧
    BoundAt Z (coordinate i) 0 (plus a (S 1)) p

def Fits (Z : Real M) (w : N M) :=
  ∀ i, i < lo w → FitsDigit Z i (lo w) (look w i)

theorem lt_iff (h : Brackets f) (i a p : N M) :
    BoundAt (record f) (coordinate i) 1 a p ↔
    ∃ n, stretch a n < stretch (lo (f (cp i n))) p := by
  rw [lower_at h]
  simp only [credit,debt,sign,Chart.exponent,coordinate,lo_cp,hi_cp,ite_true,
    zero_stretch,stretch_zero,zp,p0]

theorem gt_iff (h : Brackets f) (i a p : N M) :
    BoundAt (record f) (coordinate i) 0 a p ↔
    ∃ n, stretch (hi (f (cp i n))) p < stretch a n := by
  rw [upper_at h]
  simp only [top,baseCost,sign,Chart.exponent,coordinate,lo_cp,hi_cp,ite_true,
    zero_stretch,stretch_zero,zp,p0]

theorem within (h : Brackets f) (b : Cube f) (e : a = 0 ∨ BoundAt (record f) (coordinate i) 1 a p) :
    a ≤ pow p := by
  rcases e with rfl|e
  · exact zle _
  obtain ⟨n,l⟩ := (lt_iff h _ _ _).mp e
  apply cancel_stretch (n:=n)
  rw [scaled_pow]
  exact ll (.inr l) (stretch_mono _ (b _ _))

theorem fit_exists (h : Brackets f) (b : Cube f) (i p : N M) :
    ∃ a, FitsDigit (record f) i p a := by
  let P := fun a => a = 0 ∨ BoundAt (record f) (coordinate i) 1 a p
  have d : LocalPred M P := by
    intro Γ A a v
    have r := (FnV.fixed (comparePC (M:=M) (kon (coordinate i)) (kon 1) ident (kon p)).1).call v
    exact (v.eq (Num.const _)).or ((bitD (RV.const _) r).eq (Num.const 1))
  have t : Bounded P := ⟨S (pow p),fun _ l => ltS.mpr (within h b l)⟩
  obtain ⟨a,w,u⟩ := max_index d (.inl rfl) t
  have g : S a < plus a (S 1) := by rw [show (1:N M) = S 0 from rfl,ps,ps,p0]; exact next _
  exact ⟨a,w,((coordinates h).locate _ _ _ p g).resolve_left (fun e => u (.inr e))⟩

theorem fit_table (h : Brackets f) (b : Cube f) (p : N M) :
    ∃ w, lo w = p ∧ Fits (record f) w := by
  have d : SeqDef M (fun i => FitsDigit (record f) i p) := by
    intro Γ A i a u v
    have y := (FnV.fixed (comparePC (M:=M) (coordinatePC ident.left)
      (kon 1) ident.right (kon p)).1).call (u.cp v)
    have t := (FnV.fixed (comparePC (M:=M) (coordinatePC ident.left)
      (kon 0) (ident.right.add (kon (S 1))) (kon p)).1).call (u.cp v)
    simpa only [lo_cp,hi_cp,FitsDigit,BoundAt] using ((v.eq (Num.const 0)).or
      ((bitD (RV.const (record f)) y).eq (Num.const 1))).and
      ((bitD (RV.const (record f)) t).eq (Num.const 1))
  obtain ⟨w,r⟩ := finite_witness d p (fun i _ => fit_exists h b i p)
  have a : Inside (look w) := graph_exists (by fw)
  refine ⟨tab p (look w),lo_tab _ _,?_⟩
  unfold Fits
  rw [lo_tab]
  intro i l
  rw [look_tab a l]
  exact r _ l

/-- Every selected digit encloses the actual point between a/2^p
and (a+2)/2^p. Each comparison holds against *every* bracket. -/
theorem fit_intervals (h : Brackets f) (b : Cube f) (d : FitsDigit (record f) i p a) :
    a ≤ pow p ∧ ∀ n, stretch a n ≤ stretch (hi (f (cp i n))) p ∧
      stretch (lo (f (cp i n))) p ≤ stretch (plus a (S 1)) n := by
  refine ⟨within h b d.1,fun n => ⟨?_,?_⟩⟩
  · rcases d.1 with rfl|e
    · rw [zero_stretch]; exact zle _
    obtain ⟨m,t⟩ := (lt_iff h _ _ _).mp e
    apply cancel_stretch (n:=m)
    rw [stretch_swap a,stretch_swap (hi _)]
    apply ll (stretch_mono _ (.inr t))
    rw [stretch_swap]
    exact stretch_mono _ (h.coherent i m n)
  obtain ⟨m,t⟩ := (gt_iff h _ _ _).mp d.2
  apply cancel_stretch (n:=m)
  rw [stretch_swap (lo _),stretch_swap (plus _ _)]
  apply ll (stretch_mono _ (h.coherent i n m))
  rw [stretch_swap]
  exact stretch_mono _ (.inr t)

end RR.Internal.Rounding
