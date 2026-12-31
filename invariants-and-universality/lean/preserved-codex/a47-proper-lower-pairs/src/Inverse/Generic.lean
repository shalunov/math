import Inverse.Tickets
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

def notices (B : Real M) (e : N M) (f : Fn M) (i : N M) :=
  if Machine.Smallest (Ticket B e (lo i) (lo (hi i))) (hi (hi i))
  then cp 1 (f (hi (hi i))) else 0

theorem noticesPC (B : Real M) (e : N M) (q : Computes (bit B) f) :
    Computes (bit B) (notices B e f) := by
  have a := ticketPC B e ident.left ident.right.left ident.right.right
  have b := checkEvery (T:=fun i j => ¬Ticket B e (lo i) (lo (hi i)) j)
    (ticketPC B e ident.left.left ident.left.right.left ident.right).neg ident.right.right
  exact (a.both b).choose ((kon 1).pair (q.ap ident.right.right)) (kon 0)

theorem notices_mark (g : Enumerates (notices B e f) U) (j v : N M) :
    Mark U j v ↔ ∃ w t, Machine.Smallest (Ticket B e j w) t ∧ v = f t := by
  rw [g]
  simp only [notices,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,b⟩
    split at b
    · rename_i p
      exact ⟨_,_,p,(cp_inj b).2.symm⟩
    exact (tagged_ne _ b).elim
  rintro ⟨w,t,p,rfl⟩
  exact ⟨cp w t,by simp only [lo_cp,hi_cp,ite_eq_left p]⟩

def outWord (t : N M) := hi (hi t)

theorem notices_sparse (d : Enumerates (notices B e outWord) U) : Sparse U := by
  have u (j w t : N M) (h : Machine.Smallest (Ticket B e j w) t) :
      lo (outWord t) = lengthAt j w := h.1.2.2.2.1
  constructor
  · intro j v p
    obtain ⟨w,t,q,rfl⟩ := (notices_mark d _ _).mp p
    rw [u _ _ _ q,lengthAt]
    exact ltS.mpr (monoS (leP _ _))
  intro j v v' p p' l
  obtain ⟨w,t,q,rfl⟩ := (notices_mark d _ _).mp p
  obtain ⟨w',t',q',rfl⟩ := (notices_mark d _ _).mp p'
  rw [u _ _ _ q,u _ _ _ q',lengthAt,lengthAt] at l
  have a := injS (injS l)
  have z : w = w' := anti (drop_add (.inl a)) (drop_add (.inl a.symm))
  subst w'
  exact congrArg outWord (Machine.Smallest.eq q q')

theorem notices_hit (u : Finite.Implements (join B G) e (Cyl Z))
    (a : OneGeneric B G) (j : N M) :
    ∃ w t, Machine.Smallest (Ticket B e j w) t ∧ InCyl G (lo t) := by
  have p := noticesPC B e ident.left
  obtain ⟨U,d⟩ := represents p.1
  rcases a _ _ p d j with ⟨v,b,c⟩|⟨n,l⟩
  · obtain ⟨w,t,q,rfl⟩ := (notices_mark d _ _).mp b
    exact ⟨w,t,q,c⟩
  obtain ⟨t,q⟩ := ticket_possible u (own G n) j
  exact (l (sample (lo t)) (agreeCyl q.1.2.1)
    ⟨_,(notices_mark d _ _).mpr ⟨_,_,q,rfl⟩,sample_mem _⟩).elim

/-- The same first successful extension at (j,w) marks an input
cylinder for genericity and an output cylinder for the sparse test. -/
theorem generic_no_random (a : OneGeneric B G) (c : TLe Z (join B G)) : ¬ MartinLof B Z := by
  intro r
  have v : Computes (bit (join B G)) (Cyl Z) :=
    Computes.tab (r:=fun _ => bit Z) ident (Computes.ap c ident.right)
  obtain ⟨e,u⟩ := Finite.compile v
  have p : Computes (bit B) (notices B e outWord) := noticesPC B e ident.right.right
  obtain ⟨U,d⟩ := represents p.1
  obtain ⟨j,h⟩ := r _ _ p d (notices_sparse d).budget
  obtain ⟨w,t,q,g⟩ := notices_hit u a j
  have z : Cyl Z (lengthAt j w) = outWord t := (u _ _).mp (ticket_sound q.1 g)
  exact h ⟨_,(notices_mark d _ _).mpr ⟨_,_,q,z⟩,own _ _⟩

end Inverse
