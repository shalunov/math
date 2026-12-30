import FirstJump.Majorants.Response
/-! Passing affine constraints through the common barycentric template. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Rounding Energy Cubical
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

variable {u₀ v₀ k₀ i₀ : N M} {lev : Fn M}

def Budget (E : Real M) (lev : Fn M) :=
  ∀ (b : Real M) (g : Fn M), Brackets g → Cube g → ∀ h n,
    stretch (size (Trial E b (Chart.record g) h n) n) (lev h) ≤ pow n

def Lower (g : Fn M) (i a d : N M) :=
  ∀ p, stretch a p ≤ stretch (hi (g (cp i p))) d

def Upper (g : Fn M) (i a d : N M) :=
  ∀ p, stretch (lo (g (cp i p))) d ≤ stretch a p

def SumLe (g : Fn M) (i j k l : N M) :=
  ∀ p, plus (lo (g (cp i p))) (lo (g (cp j p))) ≤
    plus (hi (g (cp k p))) (hi (g (cp l p)))

def Coherent (g : Fn M) :=
  ∀ (h : N M) (a x y : Real M) (m : N M),
    Agree a x m → Agree a y m → bit x m = 0 → bit y m = 1 →
    let i := slot h a m
    let j := slot h x (S m)
    let k := slot h y (S m)
    SumLe g i i j k ∧ SumLe g j k i i

structure Family (E : Real M) (lev : Fn M) (b : Real M) (g : Fn M) : Prop where
  valid : Brackets g
  cube : Cube g
  coherent : Coherent g
  root : ∀ h, Upper g (slot h (Listing.blank M) 0) 1 (lev h)
  dominates : ∀ h (a : Real M) m n, ev m ≤ n →
    Lower g (slot h a m) (mass E b (Chart.record g) h n a m) n

theorem entry_cap (v : Budget E lev) (b : Real M) (h n x : N M) :
    stretch (stageMap (operator E b) n (cp x (slot h (Listing.blank M) 0))) (lev h) ≤ pow n := by
  rw [reply_eq _ _ _ _ _ (by rw [ev0]; exact zle _),mass,stretch_zero]
  exact ll (stretch_mono _ (size_mono (partR _ _ _ _ _ _ _) (trialR _ _ _ _ _) _
    (fun _ a => a.2))) (v b _ (rational_brackets x) (rational_cube x) h n)

theorem affine {F G H K : Fn M} (u : Inside F) (v : Inside G) (w : Inside H) (s : Inside K)
    (e : ∀ t, t < n → plus (F t) (G t) = plus (H t) (K t)) :
    plus (accum F n) (accum G n) = plus (accum H n) (accum K n) := by
  apply D.ind (r:=fun i => i ≤ n →
    plus (accum F i) (accum G i) = plus (accum H i) (accum K i)) _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (((accumD u i).add (accumD v i)).eq
      ((accumD w i).add (accumD s i)))
  · intro _
    rw [accum_zero u,accum_zero v,accum_zero w,accum_zero s]
  intro i h a
  rw [accum_s u,accum_s v,accum_s w,accum_s s,add_swap,add_swap (accum H i) (H i),
    h (ll (.inr (next _)) a),e _ (Sle.mp a)]

theorem mean_upper (v : Inside f)
    (e : ∀ t, t < places n → stretch (stageMap f n (cp (look z t) i₀)) d ≤ stretch a n) :
    stretch (value f n z i₀) d ≤ stretch a (depth n) := by
  rw [value,← accumulated (value_inside v _ _ _),depth,stretch_assoc,← times_pow,times_comm]
  exact sum_sub (Radius.shift_inside (value_inside v _ _ _) _) (const_in _) e

theorem mean_lower (v : Inside f)
    (e : ∀ t, t < places n → stretch a n ≤ stretch (stageMap f n (cp (look z t) i₀)) d) :
    stretch a (depth n) ≤ stretch (value f n z i₀) d := by
  rw [value,← accumulated (value_inside v _ _ _),depth,stretch_assoc,← times_pow,times_comm]
  exact sum_sub (const_in _) (Radius.shift_inside (value_inside v _ _ _) _) e

theorem pass_upper (v : Inside f) (s : FixedPoint f g)
    (e : ∀ n x, stretch (stageMap f n (cp x i₀)) d ≤ stretch a n) : Upper g i₀ a d := by
  intro p
  obtain ⟨n,z,_,_,_,w⟩ := s.2.2 (S (plus i₀ p)) 0
  have c := w i₀ p (ltS.mpr (leP _ _)) (ltS.mpr (leQ _ _))
  apply cancel_stretch (n:=depth n)
  rw [stretch_swap,stretch_swap _ p]
  apply ll (stretch_mono _ c.1)
  rw [stretch_swap]
  exact stretch_mono _ (mean_upper v (fun t _ => e _ _))

theorem pass_lower (v : Inside f) (s : FixedPoint f g)
    (e : ∃ l, ∀ {n z : N M}, d ≤ n → block f g n z l → ∀ t, t < places n →
      stretch a n ≤ stretch (stageMap f n (cp (look z t) i₀)) d) : Lower g i₀ a d := by
  intro p
  obtain ⟨l,e⟩ := e
  let r := S (plus i₀ p)
  obtain ⟨n,z,a₀,b₀,u,w⟩ := s.2.2 (plus l r) d
  have y : block f g n z l := ⟨ll (leP _ _) b₀,u,fun _ _ i j =>
    w _ _ (tll i (leP _ _)) (tll j (leP _ _))⟩
  have c := w i₀ p (tll (ltS.mpr (leP i₀ p)) (leQ _ _))
    (tll (ltS.mpr (leQ i₀ p)) (leQ _ _))
  apply cancel_stretch (n:=depth n)
  rw [stretch_swap,stretch_swap _ d]
  apply ll (stretch_mono _ (mean_lower v (e a₀ y)))
  rw [stretch_swap]
  exact stretch_mono _ c.2

theorem pass_sum (s : FixedPoint f g)
    (e : ∀ n z, d ≤ n →
      plus (value f n z i₀) (value f n z u₀) = plus (value f n z v₀) (value f n z k₀)) :
    SumLe g i₀ u₀ v₀ k₀ := by
  intro p
  let x := plus i₀ u₀
  let y := plus v₀ k₀
  obtain ⟨n,z,c,_,_,w⟩ := s.2.2 (S (plus (plus x y) p)) d
  have b := leP (plus x y) p
  have q := ltS.mpr (leQ (plus x y) p)
  have r := ll (leP x y) b
  have t := ll (leQ x y) b
  apply cancel_stretch (n:=depth n)
  rw [stretch_add,stretch_add]
  apply ll (sum_mono (w _ _ (ltS.mpr (ll (leP _ _) r)) q).1
    (w _ _ (ltS.mpr (ll (leQ _ _) r)) q).1)
  rw [← stretch_add,e n z c,stretch_add]
  exact sum_mono (w _ _ (ltS.mpr (ll (leP _ _) t)) q).2
    (w _ _ (ltS.mpr (ll (leQ _ _) t)) q).2

theorem pass_coherence (s : FixedPoint (operator E b) g) : Coherent g := by
  intro h a X Y m u v x y
  let f := operator E b
  have r := operator_inside E b
  have t (n z : N M) (d : ev (S m) ≤ n) :
      plus (value f n z (slot h X (S m))) (value f n z (slot h Y (S m))) =
        plus (value f n z (slot h a m)) (value f n z (slot h a m)) := by
    apply affine (value_inside r _ _ _) (value_inside r _ _ _) (value_inside r _ _ _)
      (value_inside r _ _ _)
    intro i _
    have w : ev m ≤ n := ll (.inr (trans (next _) (evlt (next _)))) d
    rw [reply_eq _ _ _ _ _ d,reply_eq _ _ _ _ _ d,reply_eq _ _ _ _ _ w]
    exact mass_split _ _ _ _ d u v x y
  exact ⟨pass_sum (d:=ev (S m)) s (fun n z d => (t n z d).symm),pass_sum s t⟩

theorem fixed_family (v : Budget E lev) (s : FixedPoint (operator E b) g) :
    Family E lev b g :=
  ⟨s.1,s.2.1,pass_coherence s,
    fun h => pass_upper (operator_inside _ _) s (entry_cap v b h),
    fun h a _ _ e => pass_lower (operator_inside _ _) s (lower_block E b h a s.1 e)⟩

theorem section_nonempty (v : Budget E lev) (b : Real M) :
    ∃ g, Family E lev b g ∧ Coordinates (Chart.record g) := by
  obtain ⟨g,s,c⟩ := cube_fixed_point (operator_inside E b) (operator_total E b)
  exact ⟨g,fixed_family v s,c⟩

end FirstJump.Majorants.Internal
