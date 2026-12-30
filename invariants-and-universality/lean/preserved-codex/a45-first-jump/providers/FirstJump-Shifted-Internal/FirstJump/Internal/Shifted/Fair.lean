import FirstJump.Internal.Shifted.Receiver
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


open Reading Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy
variable {P : Real M → Prop}

theorem conditioned_long (c : N M) (h : Agree s t n) :
    Agree (conditioned c s) (conditioned c t) (plus (lo c) n) := by
  intro i l
  rw [conditioned_bit,conditioned_bit]
  rcases split_sum _ _ _ l with a|⟨z,g,rfl⟩
  · rw [ite_eq_left a,ite_eq_left a]
  rw [ite_eq_right (nlt (leP _ _)),ite_eq_right (nlt (leP _ _)),Exit.cut_plus]
  exact h _ g

def pack_seed (w n q : N M) := Cyl (conditioned w (sample q)) (plus (lo w) n)

theorem pack_seed_eq (w n : N M) (s : Real M) :
    pack_seed w n (Cyl s n) = Cyl (conditioned w s) (plus (lo w) n) :=
  (cyl_eq (conditioned_long w (agreeCyl (sample_mem _)))).symm

theorem conditioned_count (w n : N M) (p : Region M P) :
    amt P (sample w) (lo w) (plus (lo w) n) =
      size (fun s => P (conditioned w s)) n := by
  let z := Num.norm (V.root M)
  have q : Inside (pack_seed w n) :=
    graph_exists (cylD (conditionedD (Num.const w) (sampleD z)) (Num.const _))
  have a : Region M (fun s => P (conditioned w s)) :=
    fun u => p (conditionedD (Num.const w) u)
  apply Card.value
  apply (size_card a n).map q
  · rintro _ _ ⟨x,rfl,_⟩ ⟨y,rfl,_⟩ h
    rw [pack_seed_eq,pack_seed_eq] at h
    have g := Exit.tail_agree (agreeCyl (by rw [h];exact own _ _ :
      InCyl (conditioned w y) (Cyl (conditioned w x) (plus (lo w) n))))
    rw [conditioned_tail,conditioned_tail] at g
    exact cyl_eq g
  intro v
  constructor
  · rintro ⟨x,rfl,t,u⟩
    exact ⟨_,⟨Exit.tail x (lo w),rfl,by change P (conditioned w _);rw [conditioned_inverse t]; exact u⟩,
      by rw [pack_seed_eq,conditioned_inverse t]⟩
  rintro ⟨_,⟨x,rfl,t⟩,rfl⟩
  exact ⟨_,pack_seed_eq _ _ _,conditioned_prefix w x,t⟩

/-- Removing the cylinder turns the same strict density margin into a
bound on the fair seed, with one uniform internal denominator. -/
theorem NearFull.fair {w : N M} (q : NearFull P w) :
    ∃ U k, (∀ s, ¬OpenAt U 0 (conditioned w s) → P (conditioned w s)) ∧
      ∀ n, plus (stretch (times (hundred M) (size
          (fun s => stage U 0 (plus (lo w) n) (conditioned w s)) n)) k) (pow n) ≤
        stretch (pow n) k := by
  obtain ⟨U,k,q,g⟩ := q
  refine ⟨U,k,fun s => q _ (conditioned_prefix _ _),fun n => ?_⟩
  have l := g (plus (lo w) n) (leP _ _)
  rw [conditioned_count _ _ (stageR _ _ _),conditioned_count _ _ (univR M)] at l
  have t : size (fun s => universeSet (conditioned w s)) n = pow n := whole n
  rwa [t] at l

variable {E : Real M} {F : Real M → M.obj} {f β C τ μ : Real M → Real M} {d : N M}

theorem Selection.fair (h : Selection F E d f β C τ μ) (x : Real M) :
    ∃ r U k, F (f x) = IU823FO.degree r ∧
      (∀ s, ¬OpenAt U 0 (conditioned (hi d) s) →
        Row (β x) (C x) (μ x) r (lo d) (conditioned (hi d) s)) ∧
      ∀ n, plus (stretch (times (hundred M) (size
          (fun s => stage U 0 (plus (lo (hi d)) n) (conditioned (hi d) s)) n)) k) (pow n) ≤
        stretch (pow n) k := by
  obtain ⟨r,g,c⟩ := h.params.condition x
  obtain ⟨U,k,a,t⟩ := c.2.2.fair
  exact ⟨r,U,k,g,a,t⟩

end FirstJump.Internal.Shifted
