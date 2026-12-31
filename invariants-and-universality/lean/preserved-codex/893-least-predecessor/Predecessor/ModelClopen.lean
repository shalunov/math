import Predecessor.ModelDeadline

/-! Converting an internal open-cover bound back to a finite, strict
sample count. All arithmetic and depth refinements take place in M. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R V Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

open RR.Internal.Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Internal.Shifted (hundred two)
open FirstJump.Internal.Estimates (compact_union)
variable {P T : Real M → Prop} {m n a b t : N M}


theorem block_pos (x : Real M) (l : m ≤ n) : 0 < amt universeSet x m n := by
  rcases zle (amt universeSet x m n) with h|h
  · have u := cylinder_mass x l
    rw [←h,zero_stretch] at u
    exact (ne_of_lt (pow_pos n) u).elim
  exact h

theorem strict_price (p : 0 < b)
    (e : plus (stretch a k) b ≤ stretch b k) : a < b := by
  apply (split_lt _ _).resolve_right
  intro h
  have d := strictR (stretch a k) p
  rw [p0] at d
  exact nlt (stretch_mono k h) (tll d e)

theorem miss_bound (p : NearFull P w) (d : Region M T) (l : Local n T)
    (v : lo w ≤ n) (u : ∀ x, P x → T x) :
    times (hundred M) (amt (fun x => ¬T x) (sample w) (lo w) n) <
      amt universeSet (sample w) (lo w) n := by
  obtain ⟨U,k,c,b⟩ := p
  let r := sample w
  let m := lo w
  let F := onBlock (fun x => ¬ T x) r m
  have g : Region M F := blockR (fun x => (d x).neg) _ _
  have t : Local n F := blockL l.neg r v
  obtain ⟨j,h,a⟩ := compact_union (E:=U) (j:=0) (B:=U) (k:=0) g t (by
    rintro x ⟨s,q⟩
    exact .inl (not_not.mp fun z => q (u x (c x s z))))
  have q : size F j ≤ amt (stage U 0 j) r m j :=
    size_mono g (blockR (stageR U 0 j) r m) _ fun x y => ⟨y.1,(a x y).elim id id⟩
  have z := llt (left_mono (hundred M) q)
    (strict_price (block_pos r (ll v h)) (b j (ll v h)))
  obtain ⟨i,rfl⟩ := apart h
  rw [size_scale g t,amt,size_scale (blockR (univR M) _ _) (blockL (univL n) r v),
    times_comm,times_shift,times_comm] at z
  exact (split_lt _ _).resolve_right fun b => nlt (stretch_mono i b) z

theorem local_fraction (p : NearFull P w) (d : Region M T) (l : Local n T)
    (v : lo w ≤ n) (u : ∀ x, P x → T x) (m : N M) (q : S m ≤ hundred M) :
    times m (amt universeSet (sample w) (lo w) n) <
      times (S m) (amt T (sample w) (lo w) n) := by
  let a := amt (fun x => ¬T x) (sample w) (lo w) n
  let b := amt T (sample w) (lo w) n
  have full : amt universeSet (sample w) (lo w) n = plus a b := by
    apply size_add (blockR (fun x => (d x).neg) _ _) (blockR d _ _)
      (blockL l.neg _ v)
    · exact fun _ s r => s.2 r.2
    intro x
    exact ⟨fun h => (em (T x)).symm.imp (fun t => ⟨h.1,t⟩) (fun t => ⟨h.1,t⟩),
      fun h => ⟨h.elim And.left And.left,trivial⟩⟩
  have t : times (S m) a < plus a b := by
    have z := miss_bound p d l v u
    rw [full] at z
    exact llt (show times (S m) a ≤ times (hundred M) a from by
      rw [times_comm,times_comm (hundred M)];exact left_mono a q) z
  rw [timesS,comm] at t
  have h : times m a < b := (split_lt _ _).resolve_right fun f => nlt (monoR a f) t
  rw [full,times_add,comm,timesS]
  exact strictR _ h

def nine (M : Model.{u}) : N M := S (pow (S (two M)))

theorem ten_le (M : Model.{u}) : S (nine M) ≤ hundred M := by
  have k (i : N M) : pow i ≤ pow (S i) := by
    rw [FirstJump.Internal.Shifted.next_power]
    exact leP _ _
  have a : two M ≤ pow (S (two M)) := by
    have b : two M = pow (S (0:N M)) := by
      rw [FirstJump.Internal.Shifted.next_power,pow,stretch_zero]
      exact (plus_one 1).symm
    exact ll (show two M ≤ pow 1 from by rw [b];exact refl _) (ll (k 1) (k (two M)))
  apply ll _ (leP _ _)
  apply ll _ (k (FirstJump.Internal.Shifted.five M))
  apply ll _ (k (S (S (two M))))
  rw [FirstJump.Internal.Shifted.next_power]
  have b := monoR (pow (S (two M))) a
  rw [two,ps,plus_one] at b
  exact b

theorem nine_tenths (p : NearFull P w) (d : Region M T) (l : Local n T)
    (v : lo w ≤ n) (u : ∀ x, P x → T x) :
    times (nine M) (amt universeSet (sample w) (lo w) n) <
      times (S (nine M)) (amt T (sample w) (lo w) n) :=
  local_fraction p d l v u _ (ten_le M)

theorem large_of_fraction (l : Local n T) (v : lo w ≤ n) (q : 1 ≤ m)
    (t : times m (amt universeSet (sample w) (lo w) n) <
      times (S m) (amt T (sample w) (lo w) n)) : Large w T := by
  refine ⟨n,v,l,?_⟩
  intro f
  rw [← cylinder_mass (sample w) v,stretch_s,←stretch_add] at f
  have z : S m ≤ plus m m := by
    have a := monoR m q
    rwa [plus_one] at a
  apply nlt _ t
  apply ll _ (left_mono m (cancel_stretch f))
  rw [times_add,←add_times,times_comm,times_comm (plus m m)]
  exact left_mono _ z

end LeastPred.Internal
