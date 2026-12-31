import CohenInternal.Weak
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R V Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

open IU823FO.Machine (Smallest)
open FirstJump.Prescribed.Internal (OneGeneric)

def Mixed (A B G R : Real M) :=
  ∀ Z, TLe Z (join B G) → ¬TLe Z B → Recover A (join B G) Z R

theorem mixed_weak_iff (ad : AD M) (a : TLe A B) :
    (∀ k, Thin (fun r => ¬Mixed A B G r) k) ↔
      ∀ r, WeakThree (join B G) r → Mixed A B G r := by
  constructor
  · intro h r w Z z o
    exact fixed_weak (a.trans (join_l _ _)) z
      (fun k => (h k).sub (fun _ t y => t (y Z z o))) w
  intro f k
  exact (weak_conull ad _ k).sub fun r h v => h (f r v)

/-- At a fixed test level j, each possible generic prefix b has a distinct
output length. The sample stored in the witness intersects both open words. -/
def Offer (A : Real M) (q : Op M) (j b t : N M) :=
  let v := lo t
  let u := lo (hi t)
  let w := lo (hi (hi t))
  let s := hi (hi (hi t))
  lo v = plus (S (S j)) b ∧ InCyl (sample u) b ∧ InCyl (sample u) w ∧ Cert A q v s w

theorem offer_check (A : Real M) (q : Op M) {j w t : Fn M}
    (J : Computes (bit A) j) (B : Computes (bit A) w) (T : Computes (bit A) t) :
    Check (bit A) (fun i => Offer A q (j i) (w i) (t i)) := by
  have f := T.right
  have g := f.right
  have h := (cert_check A q).pre (T.left.pair (g.right.pair g.left))
  simp only [lo_cp,hi_cp] at h
  exact (Check.eq T.left.left (J.succ.succ.add B)).both
    ((inCylPC f.left B).both ((inCylPC f.left g.left).both h))

def Picked (A : Real M) (q : Op M) (j r : N M) :=
  Smallest (Offer A q j (lo r)) (hi r)

theorem picked_check (A : Real M) (q : Op M) :
    Check (bit A) (fun i => Picked A q (lo i) (hi i)) :=
  (offer_check A q ident.left ident.right.left ident.right.right).both
    (checkEvery (T:=fun i k => ¬ Offer A q (lo i) (lo (hi i)) k)
      (offer_check A q ident.left.left ident.left.right.left ident.right).neg ident.right.right)

def select (A : Real M) (q : Op M) (d : Fn M) (i : N M) :=
  if Picked A q (lo i) (hi i) then cp 1 (d (hi (hi i))) else 0

theorem select_pc (A : Real M) (q : Op M) (k : Computes (Null M) d) :
    Computes (bit A) (select A q d) :=
  (picked_check A q).choose ((kon 1).pair ((lift k).ap ident.right.right)) (kon 0)

theorem chosen (h : Enumerates (select A q d) W) (j v : N M) :
    Mark W j v ↔ ∃ b t, Smallest (Offer A q j b) t ∧ d t = v := by
  rw [h]
  simp only [select,Picked,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,s⟩
    split at s
    · rename_i g; exact ⟨_,_,g,(cp_inj s).2⟩
    exact (tagged_ne _ s).elim
  rintro ⟨b,t,u,rfl⟩
  exact ⟨cp b t,by simp only [lo_cp,hi_cp,ite_eq_left u]⟩

theorem selected_sparse (h : Enumerates (select A q lo) W) : Sparse W := by
  constructor
  · intro j v m
    obtain ⟨b,t,x,rfl⟩ := (chosen h _ _).mp m
    rw [x.1.1]
    exact tll (next _) (leP _ _)
  intro j w v l r t
  obtain ⟨b,u,x,rfl⟩ := (chosen h _ _).mp l
  obtain ⟨c,y,z,rfl⟩ := (chosen h _ _).mp r
  have e : b = c := cancel (x.1.1.symm.trans (t.trans z.1.1))
  subst c
  exact congrArg lo (x.eq z)

end CohenWords.Internal
