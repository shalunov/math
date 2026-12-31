import MartinLR.Passage.Empirical
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

variable {k₀ : N M} {r : Real M} {c₀ : Coins m}
local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩

theorem high_fraction (e : plus x y = m) (b : stretch y (S 1) < m) :
    six m < eight x := by
  have h := stretch_lt 1 b
  rw [←stretch_assoc,plus_one,←eight_eq,show (1:N M) = S 0 from rfl,stretch_s,stretch_zero] at h
  have v := strictR (six m) h
  rw [show plus (six m) (plus m m) = eight m from by unfold six eight ev;ac_rfl] at v
  have z : eight m = plus (eight x) (eight y) := by
    rw [←e,eight_eq,eight_eq,eight_eq,stretch_add]
  rw [z] at v
  apply (total (eight x) (six m)).resolve_left
  exact fun t => nlt (monoL _ t) v

def leaks (c : Coins m) (B : Real M) (k i : N M) (r : Real M) :=
  m ≤ stretch (cond c (ind (Tail B 0 k c.width)) i r) (S 1)

theorem leaksD (c : Coins m) (B : Real M) (k : N M) : ChoiceDef M (leaks c B k) :=
  fun i x => (Num.const _).le (stretchD (condD c (indM (tailR B 0 k c.width)) i x)
    (Num.const _))

theorem leaksL (c : Coins m) (B : Real M) (k i : N M) : Local i (leaks c B k i) := by
  intro x y a b
  unfold leaks
  rwa [←cw c _ i _ _ a]

theorem everyL (c : Coins m) (B : Real M) (k : N M) :
    Local c.width (ever c k (leaks c B k)) := by
  rintro x y h ⟨i,u,v,z⟩
  exact ⟨i,u,v,leaksL c B k i _ _ (h.mono v) z⟩

theorem small_leaks (c : Coins m) (d : NearStage B 0 (plus (S 1) l) k₀)
    (v : k₀ ≤ c.width) : Thin (ever c k₀ (leaks c B k₀)) l := by
  have h : Region M (ever c k₀ (leaks c B k₀)) := everR _ _ (leaksD _ _ _)
  have y : Local c.width (ever c k₀ (leaks c B k₀)) := everyL _ _ _
  have q : Measured (ind (Tail B 0 k₀ c.width)) := indM (tailR _ _ _ _)
  have a := maximal (d₀:=1) (z₀:=pow (S 1)) q (indW (tailL B 0 v))
    (constM 1) (fun _ _ _ => rfl) v (leaksD c B k₀) (leaksL _ _ _) (by
      intro i x _ _ p
      rw [times_one,power_left]
      exact p)
  rw [one_cross _ (indM h),times_one,times_comm 1,times_one,one_cross _ q,times_one,
      ind_mass c h y,ind_mass c (tailR B 0 k₀ c.width) (tailL B 0 v),power_left] at a
  have z := near_tail d v
  rw [stretch_assoc] at z
  exact Reading.clopen_thin h y (ll (stretch_mono l a) z)

theorem left_split (v : Reading.leftIn B k₀ r) (b : k₀ ≤ l) (c : Coins m) :
    plus (cond c (ind (Reading.leftIn B c.width)) l r)
      (cond c (ind (Tail B 0 k₀ c.width)) l r) = m := by
  let f := fun y => patch l r y
  have y : Transform f := fun u => patchD (Num.const l) (RV.const r) u
  have q : Measured (fun x => ind (Reading.leftIn B c.width) (f x)) :=
    fun u => indM (Reading.leftR B c.width) (y u)
  have z : Measured (fun x => ind (Tail B 0 k₀ c.width) (f x)) :=
    fun u => indM (tailR B 0 k₀ c.width) (y u)
  unfold Energy.cond
  rw [←mass_plus c q z]
  have d : (fun x => plus (ind (Reading.leftIn B c.width) (f x))
      (ind (Tail B 0 k₀ c.width) (f x))) = constant 1 := by
    funext x
    have k : ¬ stage B 0 k₀ (f x) := by
      apply Reading.leftL B k₀ r _ _ v
      intro j p
      unfold f
      rw [patch_bit,ite_eq_left (tll p b)]
    unfold ind constant
    by_cases g : stage B 0 c.width (f x)
    · rw [ite_eq_left (show Tail B 0 k₀ c.width (f x) from ⟨g,k⟩),ite_eq_right (fun h => h g),zp]
    rw [ite_eq_left (show Reading.leftIn B c.width (f x) from g),ite_eq_right (fun h => g h.1),p0]
  rw [d]
  exact times_one _

theorem safe_density (h : Reading.leftIn B k₀ r) (a : ¬ever c₀ k₀ (leaks c₀ B k₀) r)
    (b : k₀ ≤ l) (z : l ≤ c₀.width) :
    six m < eight (cond c₀ (ind (Reading.leftIn B c₀.width)) l r) :=
  high_fraction (left_split h b c₀) ((total _ _).resolve_left fun x => a ⟨l,b,z,x⟩)

end MartinLR.Weighted
