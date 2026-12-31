import MartinLR.Weighted.Local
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
variable {F H : Real M → N M}

def mask (t : N M) (F : Real M → N M) (w : N M) :=
  if Level t w then F (sample w) else 0
def integral (t : N M) (F : Real M → N M) :=
  sigma (S (lastWord t)) (mask t F)

theorem maskIn (f : Measured F) (t : N M) : Inside (mask t F) := by
  let i := Num.norm (V.root M)
  exact graph_exists (Num.cond (levelD (Num.const t) i) (f (sampleD i)) (Num.const _))
theorem integral_mono (f : Measured F) (g : Measured H) (t : N M)
    (d : ∀ x, F x ≤ H x) : integral t F ≤ integral t H := by
  apply sigma_mono (maskIn f _) (maskIn g _)
  intro w _
  unfold mask
  split
  · exact d _
  exact refl _

theorem integral_eq (t : N M) (d : ∀ x, F x = H x) : integral t F = integral t H :=
  congrArg (integral t) (funext d)

theorem integral_plus (f : Measured F) (g : Measured H) (t : N M) :
    integral t (fun x => plus (F x) (H x)) = plus (integral t F) (integral t H) := by
  unfold integral
  rw [←sigma_add (maskIn f _) (maskIn g _)]
  apply congrArg (sigma _)
  funext w
  unfold mask
  split
  · rfl
  exact (p0 _).symm

theorem integral_times (f : Measured F) (t p : N M) :
    integral t (fun x => times p (F x)) = times p (integral t F) := by
  unfold integral
  rw [← sigma_times p (maskIn f _)]
  apply congrArg (sigma _)
  funext w
  unfold mask
  split
  · rfl
  exact (times_zero _).symm

theorem integral_ind {P : Real M → Prop} (d : Region M P) (l : Local t P) :
    integral t (ind P) = size P t := by
  have z : mask t (ind P) = fun w => if slice P t w then 1 else 0 := by
    funext w
    unfold mask ind
    rw [slice_iff l]
    by_cases a : Level t w <;> by_cases b : P (sample w) <;> simp [a,b]
  rw [integral,z,tally_eq]
  have c := tally_card (slice_local d t) (S (lastWord t))
  have e : (fun w => slice P t w ∧ w < S (lastWord t)) = slice P t := by
    funext w
    apply propext
    refine ⟨And.left,fun h => ⟨h,ltS.mpr (level_le _ _ ?_)⟩⟩
    obtain ⟨a,g,_⟩ := h
    exact ⟨_,g⟩
  rw [e] at c
  exact c.eq (size_card d _)

theorem integral_const (t a : N M) :
    integral t (fun _ => a) = stretch a t := by
  have g := integral_times (indM (Reading.univR M)) t a
  rw [integral_ind (Reading.univR M) (Reading.univL t),show size Reading.universeSet t = pow t
    from whole _,power_right] at g
  exact (integral_eq (H:=fun r => times a (ind Reading.universeSet r)) t
    (fun _ => by rw [ind,ite_eq_left (show Reading.universeSet _ from trivial),times_one])).trans g

def vouchers (F : Real M → N M) (t : N M) (z : N M) :=
  ∃ w j, Level t w ∧ j < F (sample w) ∧ z = cp w j
theorem voucher_card (f : Measured F) (t : N M) :
    Card (vouchers F t) (integral t F) := by
  let R := fun w i => i < mask t F w
  have e : vouchers F t = pile (S (lastWord t)) R := by
    funext z
    apply propext
    constructor
    · rintro ⟨w,i,l,h,rfl⟩
      exact ⟨_,_,ltS.mpr (level_le _ _ l),by unfold R mask; rwa [ite_eq_left l],rfl⟩
    rintro ⟨w,i,_,h,rfl⟩
    unfold R mask at h
    split at h
    · exact ⟨_,_,by assumption,h,rfl⟩
    exact (lt0 _ h).elim
  rw [e]
  exact pile_card (fun i j => j.lt ((FnV.fixed (maskIn f t)).call i))
    (maskIn f t) fun _ _ => segment_card _

def childVoucher (b x : N M) := cp (extend (lo x) b) (hi x)
theorem childVoucherIn (b : N M) : Inside (childVoucher b) := by
  let i := Num.norm (V.root M)
  exact graph_exists ((i.lo.lo.s.cp ((Num.const _).cp i.lo.hi)).cp i.hi)
theorem full_child (l : Level t w) (d : n = 0 ∨ n = 1) :
    Agree (sample w) (sample (extend w n)) t := by
  obtain ⟨x,rfl⟩ := l
  let g := agreeCyl (sample_mem (Cyl x t))
  obtain ⟨y,e⟩ := child (n:=t) (w:=Cyl x t) ⟨x,rfl⟩ d
  have b := agreeCyl (sample_mem (Cyl y (S t)))
  have a := e
  rw [cyl_extend] at a
  have p := (extend_inj (n:=t) ⟨x,rfl⟩ ⟨y,rfl⟩ a).1
  rw [e,p]
  let q := agreeCyl (sample_mem (Cyl y t))
  exact fun i h => (q i h).symm.trans (b i (IU823FO.trans h (next _)))

theorem integral_next (f : Measured F) (l : Window t F) :
    integral (S t) F = ev (integral t F) := by
  have eq (w j b : N M) : childVoucher b (cp w j) = cp (extend w b) j := by
    simp only [childVoucher,lo_cp,hi_cp]
  have inj (i j b c : N M) (u : vouchers F t i) (v : vouchers F t j)
      (e : childVoucher b i = childVoucher c j) : i = j ∧ b = c := by
    obtain ⟨w,a,h,_,rfl⟩ := u
    obtain ⟨r,k,y,_,rfl⟩ := v
    rw [eq,eq] at e
    obtain ⟨q,rfl⟩ := cp_inj e
    obtain ⟨rfl,g⟩ := extend_inj h y q
    exact ⟨rfl,g⟩
  apply (voucher_card f _).eq
  apply twice (voucher_card f t) (childVoucherIn 0) (childVoucherIn 1)
    (fun _ _ a b e => (inj _ _ _ _ a b e).1) (fun _ _ a b e => (inj _ _ _ _ a b e).1)
    (fun _ _ a b e => nz (inj _ _ _ _ a b e).2.symm)
  intro z
  constructor
  · rintro ⟨w,j,h,k,rfl⟩
    obtain ⟨u,r,g⟩ := parent h
    refine ⟨cp u j,⟨u,j,r,?_,rfl⟩,?_⟩
    · rcases g with rfl|rfl
      · rwa [l _ _ (full_child r (.inl rfl))]
      rwa [l _ _ (full_child r (.inr rfl))]
    rw [eq,eq]
    exact g.imp (fun p => by rw [p]) (fun p => by rw [p])
  rintro ⟨_,⟨w,j,h,k,rfl⟩,b⟩
  have a (n : N M) (d : n = 0 ∨ n = 1) : vouchers F (S t) (childVoucher n (cp w j)) := by
    rw [eq]
    exact ⟨_,_,child h d,by rwa [←l _ _ (full_child h d)],rfl⟩
  rcases b with rfl|rfl
  · exact a _ (.inl rfl)
  exact a _ (.inr rfl)
end MartinLR.Weighted
