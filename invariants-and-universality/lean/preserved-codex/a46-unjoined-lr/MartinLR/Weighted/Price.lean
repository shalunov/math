import MartinLR.Weighted.Fresh
import MartinLR.TagCover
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

variable {P : N M → Prop} {l : N M}

theorem ticketIn (d : LocalPred M P) (t : N M) : Inside (ticket P t) :=
  Family.col (Family.totals (ticketsD d)) _
theorem ticket_s (d : LocalPred M P) (i t : N M) :
    ticket P (S t) i = plus (ev (ticket P t i)) (Tickets P i t) :=
  collectS (graph_exists (ticketsD d (Num.const _) (Num.norm (V.root M)))) _
theorem ticket_none (d : LocalPred M P) (i t : N M) (a : ¬ (P i ∧ levelOf i < t)) :
    ticket P t i = 0 := by
  apply D.ind (r:=fun k => k ≤ t → ticket P k i = 0) _ _ _ t (refl _)
  · let k := Num.norm (V.root M)
    exact (k.le (Num.const _)).imp ((Family.totals (ticketsD d) (Num.const _) k).eq (Num.const _))
  · intro _
    exact collect0 (graph_exists (ticketsD d (Num.const _) (Num.norm (V.root M))))
  intro k h r
  have b : ¬(P i ∧ levelOf i = k) :=
    fun e => a ⟨e.1,llt (.inl e.2) (Sle.mp r)⟩
  rw [ticket_s d,h (le_of_lt (Sle.mp r)),Tickets,ite_eq_right b,ev,p0,p0]

theorem ticket_yes (d : LocalPred M P) (i t : N M) (a : P i) (b : levelOf i < t) :
    stretch (ticket P t i) (S (levelOf i)) = pow t := by
  apply D.ind (r:=fun k => levelOf i < k → stretch (ticket P k i) (S (levelOf i)) = pow k) _ _ _ t b
  · let k := Num.norm (V.root M)
    exact ((Num.const _).lt k).imp
      ((stretchD (Family.totals (ticketsD d) (Num.const _) k) (Num.const _)).eq (powD k))
  · intro h; exact (lt0 _ h).elim
  intro k h r
  rw [ticket_s d,Tickets]
  rcases ltS.mp r with z|z
  · subst k
    rw [ite_eq_left (And.intro a rfl),ticket_none d _ _ (fun b => ir _ b.2),ev,p0,zp]
    rfl
  rw [ite_eq_right (fun b => ne_of_lt z b.2),p0,ev,stretch_add,h z]
  exact (stretch_s 1 _).symm


variable {L : Table M} {H : N M → Prop} {f : Fn M}

theorem sum_embed (u : Inside a) (v : Inside b) (g : Inside f)
    (e : ∀ i, i < n → a i ≠ 0 → f i < m ∧ a i ≤ b (f i))
    (r : ∀ i j, a i ≠ 0 → a j ≠ 0 → f i = f j → i = j) :
    sigma n a ≤ sigma m b := by
  have c (p : Fn M) (h : Inside p) (k : N M) :
      Card (pile k (fun x y => y < p x)) (sigma k p) :=
    pile_card (fun i j => j.lt ((FnV.fixed h).call i)) h (fun _ _ => segment_card _)
  let w := Num.norm (V.root M)
  have y : Inside (fun x => cp (f (lo x)) (hi x)) := graph_exists (((FnV.fixed g).call w.lo).cp w.hi)
  apply (c _ u _).le (c _ v _) y
  · rintro _ ⟨i,j,k,h,rfl⟩
    have l := e i k (fun z => lt0 _ (z ▸ h))
    rw [lo_cp,hi_cp]
    exact ⟨_,_,l.1,tll h l.2,rfl⟩
  rintro _ _ ⟨i,j,_,h,rfl⟩ ⟨s,t,_,k,rfl⟩ l
  simp only [lo_cp,hi_cp] at l
  obtain ⟨d,rfl⟩ := cp_inj l
  rw [r i s (fun z => lt0 _ (z ▸ h)) (fun z => lt0 _ (z ▸ k)) d]

/-- Actual increments use the independent-event width l+3 since each
increment itself costs 2^(-l-1). -/
def pack (i : N M) := cp (S (S (S (levelOf i)))) i
def request (P : N M → Prop) (i : N M) := pack (hi i) = i ∧ P (hi i)
def unpack (H : N M → Prop) (i : N M) := H (pack i)

theorem packPC (d : Computes o a) : Computes o (fun i => pack (a i)) :=
  d.right.left.succ.succ.succ.pair d

theorem packed_list (d : Check (bit X) P) : Blocks.Listed X (request P) := by
  have e : Check (bit X) (request P) := (Check.eq (packPC ident.right) ident).both (d.pre ident.right)
  exact ⟨_,e.pre ident.left,fun i => ⟨fun h => ⟨0,by rwa [lo_cp]⟩,fun ⟨_,h⟩ => by rwa [lo_cp] at h⟩⟩

theorem unpackD (d : LocalPred M H) : LocalPred M (unpack H) :=
  fun i => d (i.hi.lo.s.s.s.cp i)

theorem rate_eq (z : H (pack x)) (g : pack x < n) :
    stretch (Blocks.rate H n (pack x)) (S (S (S (levelOf x)))) = pow n := by
  have l := ll (lo_le _) (le_of_lt g)
  obtain ⟨j,r⟩ := apart l
  rw [Blocks.rate,ite_eq_left z,r,cut_plus,pow,pack,lo_cp,comm,pow,stretch_assoc]

theorem pack_charge (d : Check (bit X) P) (n : N M) :
    stretch (Blocks.price (request P) n n) (S 1) ≤ flat P n n := by
  have h : LocalPred M (request P) := (packed_list d).pred
  rw [Blocks.price,←sigma_scale _ (Blocks.rateIn h _),flat]
  have u : Inside (hi (M:=M)) := graph_exists (Num.norm (V.root M)).hi
  apply sum_embed (scale_inside _ (Blocks.rateIn h n)) (ticketIn d.localPred _) u
  · intro i a b
    by_cases e : request P i
    · obtain ⟨x,k,rfl⟩ : ∃ x, P x ∧ i = pack x := ⟨hi i,e.2,e.1.symm⟩
      rw [show hi (pack x) = x from hi_cp _ _]
      have y := llt (cpL _ _) a
      have v : levelOf x < n :=
        llt (ll (.inr (next _)) (ll (.inr (next _)) (.inr (next _)))) y
      refine ⟨llt (cpR _ _) a,cancel_stretch (n:=S (levelOf x)) ?_⟩
      rw [ticket_yes d.localPred _ _ k v,stretch_swap,
        show S (1:N M) = S (S 0) from rfl,stretch_s,stretch_s,stretch_zero]
      have w := rate_eq e a
      rw [stretch_s,stretch_s] at w
      exact .inl w
    rw [Blocks.rate,ite_eq_right e,zero_stretch] at b
    exact (b rfl).elim
  intro i j a b l
  have z (i : N M) (c : stretch (Blocks.rate (request P) n i) (S 1) ≠ 0) :
      request P i := by
    apply Classical.byContradiction
    intro e
    rw [Blocks.rate,ite_eq_right e,zero_stretch] at c
    exact c rfl
  exact (z i a).1.symm.trans ((congrArg pack l).trans (z j b).1)

theorem unpack_charge (d : LocalPred M H) (k t n : N M) (h : ∀ i, i < k → pack i < n) :
    stretch (flat (unpack H) k t) n ≤ stretch (Blocks.price H n n) (S (S t)) := by
  rw [flat,Blocks.price,←sigma_scale _ (ticketIn (unpackD d) _),←sigma_scale _ (Blocks.rateIn d _)]
  apply sum_embed (scale_inside _ (ticketIn (unpackD d) _)) (scale_inside _ (Blocks.rateIn d _))
    (packPC (ident (o:=Null M))).1
  · intro i a b
    have p : unpack H i ∧ levelOf i < t := by
      apply Classical.byContradiction
      intro e
      rw [ticket_none (unpackD d) _ _ e,zero_stretch] at b
      exact b rfl
    refine ⟨h i a,cancel_stretch (n:=S (levelOf i)) ?_⟩
    rw [stretch_swap,ticket_yes (unpackD d) _ _ p.1 p.2,scaled_pow,
      stretch_swap (Blocks.rate H _ _),stretch_s,stretch_s]
    have y := rate_eq (H:=H) p.1 (h i a)
    rw [stretch_s,stretch_s] at y
    rw [←y,stretch_add,stretch_add]
    exact refl _
  exact fun _ _ _ _ l => (cp_inj l).2

theorem unpack_budget (d : LocalPred M H) (s : N M)
    (b : ∀ n, Blocks.price H n n ≤ stretch (pow n) s) :
    BoundedMass (allocation (unpack H)) (pow (S (S s))) := by
  apply flat_to_mass (unpackD d)
  intro k t
  obtain ⟨n,r⟩ := finite_bound (packPC (ident (o:=Null M))).1 k
  have u := ll (unpack_charge d k t (S n) (fun i a => ltS.mpr (r i a)))
    (stretch_mono _ (b (S n)))
  rw [scaled_pow (S n),stretch_swap (pow s)] at u
  have z := cancel_stretch u
  rw [stretch_s,stretch_s,←stretch_add,←stretch_add] at z
  rw [pow,stretch_s,stretch_s]
  exact z
end MartinLR.Weighted
