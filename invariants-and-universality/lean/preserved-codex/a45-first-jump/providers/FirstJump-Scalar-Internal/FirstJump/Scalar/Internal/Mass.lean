import FirstJump.Scalar.Internal.Order
import RR.ModelPile

/-! A sharp 5/4 image-charge bound. Subdivide each target cell into
four and send the four lower corners into five slots per source cell. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}

open RR.Internal.Listing.Lottery (pile copies_card pile_iff)
variable {P Q : Real M → Prop}
variable {i₀ j₀ : N M}

def Ranks (P : Real M → Prop) (n x : N M) := ∃ X, P X ∧ rank X n = x

theorem ranksD (p : Region M P) (n : N M) : LocalPred M (Ranks P n) := by
  intro Γ A i v
  apply D.exR
  let y := RV.view (V.last A)
  exact (p y).and ((rankD y (Num.const _)).eq v.up)

theorem ranks_card (p : Region M P) (n : N M) : Card (Ranks P n) (size P n) := by
  apply (size_card p n).map (number_in n)
  · rintro _ _ ⟨r,rfl,_⟩ ⟨s,rfl,_⟩
    exact number_inj _ _ ⟨r,rfl⟩ ⟨s,rfl⟩
  intro i
  constructor
  · rintro ⟨r,h,rfl⟩
    exact ⟨_,⟨r,rfl,h⟩,number_cyl _ _⟩
  rintro ⟨_,⟨r,rfl,h⟩,rfl⟩
  exact ⟨r,h,(number_cyl _ _).symm⟩

theorem ranks_copies (p : Region M P) (n k : N M) :
    Card (pile k (fun _ => Ranks P n)) (k ⊠ size P n) := by
  rw [times_comm]
  exact copies_card (ranksD p n) (ranks_card p n) k

theorem succ_mul (x y : N M) : S x ⊠ y = x ⊠ y ⊞ y := by rw [plus_one,add_times,unit_times]

def slot (u q x : N M) := minim (fun i => x < u ⊞ S i ⊠ q)
theorem slotD (a : Num A i) (b : Num A j) (c : Num A k) :
    Num A (fun z => slot (i z) (j z) (k z)) :=
  minD (P:=fun z t => k z < i z ⊞ S t ⊠ j z)
    (c.up.lt (a.up.add (timesD (Num.norm (V.last _)).s b.up)))

theorem slot_spec (a : u₀ ≤ x) (b : x < u₀ ⊞ S n ⊠ q) :
    slot u₀ q x ≤ n ∧ u₀ ⊞ slot u₀ q x ⊠ q ≤ x ∧ x < u₀ ⊞ S (slot u₀ q x) ⊠ q := by
  have p : LocalPred M (fun i => x < u₀ ⊞ S i ⊠ q) :=
    fun i => (Num.const _).lt ((Num.const _).add (timesD i.s (Num.const _)))
  have h := min_spec (P:=fun i => x < u₀ ⊞ S i ⊠ q) p ⟨n,b⟩
  refine ⟨(total _ _).resolve_right (fun e => h.2 _ e b),?_,h.1⟩
  rcases casesN (slot u₀ q x) with z|⟨k,e⟩
  · rw [z,zeroL,p0];exact a
  rw [e]
  exact (total _ _).resolve_right (h.2 _ (by change k < slot u₀ q x;rw [e];exact next _))

def tick (y i : N M) := y ⊠ quad 1 ⊞ i
def corner (d y i : N M) := tick y i ⊠ quarter d

theorem tick_lt (u : i₀ < quad 1) (y : N M) : tick y i₀ < S y ⊠ quad 1 := by
  rw [tick,succ_mul];exact strictR _ u

theorem tick_mono (a : x < y) (b : i₀ < quad 1) (j₀ : N M) : tick x i₀ < tick y j₀ :=
  tll (tick_lt b _) (ll (times_mono (Sle.mpr a) _) (leP _ _))

theorem tick_inj (a : i₀ < quad 1) (b : j₀ < quad 1) (e : tick x i₀ = tick y j₀) :
    x = y ∧ i₀ = j₀ := by
  have r : x = y := anti ((total _ _).resolve_right (fun t => ne_of_lt (tick_mono t b _) e.symm))
    ((total _ _).resolve_right (fun t => ne_of_lt (tick_mono t a _) e))
  subst y
  exact ⟨rfl,cancel e⟩

theorem corner_range (a : i₀ < quad 1) (v : 0 < d) (y : N M) :
    y ⊠ scale d ≤ corner d y i₀ ∧ corner d y i₀ < S y ⊠ scale d := by
  have e (z : N M) : z ⊠ quad 1 ⊠ quarter d = z ⊠ scale d := by
    rw [assoc_mul,quad_mul];rfl
  exact ⟨ll (.inl (e _).symm) (times_mono (leP _ _) _),
    tll (strict_times (tick_lt a _) (quarter_pos v)) (.inl (e _))⟩

def allocate (d s t z : N M) :=
  let x := corner d (hi z) (lo z)
  let b := cross d s t x
  cp (slot (numerator d s t b) (quarter d) x) b

theorem allocate_inside (d s t : N M) : Inside (allocate d s t) := by
  let z := Num.norm (V.root M)
  have p := timesD ((timesD z.hi (Num.const (quad 1))).add z.lo) (Num.const (quarter d))
  have b := crossD (Num.const d) (Num.const s) (Num.const t) p
  exact graph_exists ((slotD (numeratorD (Num.const _) (Num.const _) (Num.const _) b)
    (Num.const _) p).cp b)

def Ticket (d s t y i₀ b j₀ : N M) :=
  b < d ∧ Box d s t b y ∧ j₀ < S (quad 1) ∧
  numerator d s t b ⊞ j₀ ⊠ quarter d ≤ corner d y i₀ ∧
  corner d y i₀ < numerator d s t b ⊞ S j₀ ⊠ quarter d

theorem ticket (a : i₀ < quad 1) (v : y < d) (p : s < d) (q : t < d) :
    ∃ j₀ b, allocate d s t (cp i₀ y) = cp j₀ b ∧ Ticket d s t y i₀ b j₀ := by
  have u := llt (zle _) v
  have r := corner_range a u y
  have h := crossing u (tll r.2 (times_mono (Sle.mpr v) _)) s t
  let b := cross d s t (corner d y i₀)
  have l := (two_sided (.inr (next b)) (Sle.mpr h.1) (.inr p) (.inr q)).2
  rw [plus_one b,Exit.cut_plus,unit_times,← plus_one] at l
  have e : five (quarter d) = S (quad 1) ⊠ quarter d := by rw [succ_mul,quad_mul];rfl
  rw [e] at l
  obtain ⟨k,w,z⟩ := slot_spec h.2.1 (tll h.2.2 l)
  refine ⟨_,b,?_,h.1,⟨ll h.2.1 (.inr r.2),?_⟩,ltS.mpr k,w,z⟩
  · simp only [allocate,hi_cp,lo_cp];rfl
  exact ll (ll r.1 (.inr h.2.2)) (ordered (refl _) (Sle.mpr h.1) (.inr p)
    (.inr q) (.inr (next _)) (.inr (next _)))

theorem ticket_le {i₁ j₁ : N M} (a : Ticket d s t x i₀ b j₁)
    (v : Ticket d s t y i₁ b j₁) : tick x i₀ ≤ tick y i₁ := by
  apply (total _ _).resolve_right
  intro h
  have u := monoL (quarter d) v.2.2.2.1
  rw [add_assoc,← succ_mul,corner,← succ_mul] at u
  exact nlt (ll u (times_mono (Sle.mpr h) _)) a.2.2.2.2

theorem image_charge (p : Region M P) (q : Region M Q) (n : N M) (R T : Real M)
    (sub : ∀ X Y, Q Y → Cell R T X Y n → P X) :
    quad (size Q n) ≤ five (size P n) := by
  rw [← quad_mul,show five (size P n) = S (quad 1) ⊠ size P n by rw [succ_mul,quad_mul];rfl]
  apply (ranks_copies q _ _).le (ranks_copies p _ _) (allocate_inside (pow n) (rank R n) (rank T n))
  · rintro _ ⟨i,_,l,⟨Y,h,rfl⟩,rfl⟩
    obtain ⟨j,b,e,a⟩ := ticket l (rank_bound Y n) (rank_bound R n) (rank_bound T n)
    obtain ⟨X,w⟩ := rank_onto a.1
    rw [e,pile_iff]
    exact ⟨a.2.2.1,X,sub X Y h (by unfold Cell; rw [w];exact a.2.1),w⟩
  rintro _ _ ⟨i,_,l,⟨Y,_,rfl⟩,rfl⟩ ⟨j,_,m,⟨Z,_,rfl⟩,rfl⟩ e
  obtain ⟨_,_,v,a⟩ := ticket l (rank_bound Y n) (rank_bound R n) (rank_bound T n)
  obtain ⟨_,_,w,b⟩ := ticket m (rank_bound Z n) (rank_bound R n) (rank_bound T n)
  rw [v,w] at e
  obtain ⟨rfl,rfl⟩ := cp_inj e
  obtain ⟨u,rfl⟩ := tick_inj l m (anti (ticket_le a b) (ticket_le b a))
  rw [u]

theorem coarse_charge (p : Region M P) (q : Region M Q) (n : N M) (R T : Real M)
    (sub : ∀ X Y, Q Y → Cell R T X Y n → P X) :
    size Q n ≤ size P n ⊞ size P n := by
  let x := size P n
  have w := ll (image_charge p q n R T sub)
    (monoR (quad x) (show x ≤ quad x from ll (leP _ _) (leP _ _)))
  have z : quad x ⊞ quad x = quad (x ⊞ x) := by unfold quad;ac_rfl
  rw [z,← quad_mul (size Q n),← quad_mul (x ⊞ x)] at w
  rw [times_comm,times_comm (quad _)] at w
  exact strip_mul (a:=quad 1) (tll (next (0:N M)) (ll (leP _ _) (leP _ _))) w

end FirstJump.Scalar.Internal
